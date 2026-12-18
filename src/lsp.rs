use std::collections::{BTreeMap, HashMap};
use std::io::{self, BufRead, BufReader, Write};

use crate::ast::{Block, Expr, ExprKind, FStrPart, FnDecl, Item, Program, Stmt};
use crate::checker;
use crate::diag::{DiagnosticBag, Severity};
use crate::fmt;
use crate::lexer;
use crate::parser;
use crate::types::{CheckedProgram, FnSig, SelfMode, Type};

#[derive(Debug, Clone)]
pub struct DocumentState {
    pub uri: String,
    pub text: String,
    pub version: Option<i64>,
    pub program: Option<Program>,
    pub checked: Option<CheckedProgram>,
    pub diags: DiagnosticBag,
}

#[derive(Debug, Default)]
pub struct LspState {
    pub initialized: bool,
    pub shutdown_requested: bool,
    pub should_exit: bool,
    pub documents: HashMap<String, DocumentState>,
}

impl LspState {
    pub fn new() -> Self {
        Self::default()
    }
}

/// Run the Monster Language Server over `stdin`/`stdout` using LSP
/// `Content-Length: N\r\n\r\n` JSON-RPC 2.0 framing.
pub fn run_stdio() -> io::Result<()> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = stdout.lock();
    let mut state = LspState::new();

    while !state.should_exit {
        let Some(body) = read_lsp_message(&mut reader)? else {
            break;
        };
        let responses = handle_message(&mut state, &body);
        for resp in responses {
            write_lsp_message(&mut writer, &resp)?;
        }
    }

    Ok(())
}

fn read_lsp_message<R: BufRead>(reader: &mut R) -> io::Result<Option<String>> {
    let mut content_length: Option<usize> = None;
    let mut saw_any_header = false;

    loop {
        let mut line = String::new();
        let n = reader.read_line(&mut line)?;
        if n == 0 {
            if !saw_any_header {
                return Ok(None);
            }
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "unexpected EOF while reading LSP headers",
            ));
        }
        saw_any_header = true;
        let trimmed = line.trim_end_matches(&['\r', '\n'][..]);
        if trimmed.is_empty() {
            break;
        }
        if let Some((name, value)) = trimmed.split_once(':') {
            if name.trim().eq_ignore_ascii_case("content-length") {
                let len = value.trim().parse::<usize>().map_err(|e| {
                    io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("invalid Content-Length header `{}`: {}", value.trim(), e),
                    )
                })?;
                content_length = Some(len);
            }
        }
    }

    let len = content_length.ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidData, "missing Content-Length header")
    })?;
    let mut buf = vec![0u8; len];
    reader.read_exact(&mut buf)?;
    let body = String::from_utf8(buf).map_err(|e| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("LSP body is not valid UTF-8: {}", e),
        )
    })?;
    Ok(Some(body))
}

fn write_lsp_message<W: Write>(writer: &mut W, body: &str) -> io::Result<()> {
    write!(writer, "Content-Length: {}\r\n\r\n{}", body.len(), body)?;
    writer.flush()
}

/// Process a single JSON-RPC 2.0 request or notification body and return any
/// outgoing JSON-RPC message bodies (responses and/or notifications).
pub fn handle_message(state: &mut LspState, json_body: &str) -> Vec<String> {
    let msg = match json::parse(json_body) {
        Ok(v) => v,
        Err(e) => {
            return vec![json_rpc_error(&Json::Null, -32700, &format!("parse error: {}", e))];
        }
    };

    let Some(obj) = msg.as_object() else {
        return vec![json_rpc_error(&Json::Null, -32600, "invalid request: expected JSON object")];
    };

    let id = obj.get("id").cloned();
    let Some(method) = obj.get("method").and_then(|m| m.as_str()) else {
        if let Some(id_val) = id {
            return vec![json_rpc_error(&id_val, -32600, "invalid request: missing method")];
        }
        return Vec::new();
    };
    let params = obj.get("params");

    match method {
        "initialize" => {
            let id_val = id.unwrap_or(Json::Null);
            let result = Json::object(vec![
                (
                    "capabilities",
                    Json::object(vec![
                        ("textDocumentSync", Json::Int(1)),
                        ("hoverProvider", Json::Bool(true)),
                        ("documentFormattingProvider", Json::Bool(true)),
                    ]),
                ),
                (
                    "serverInfo",
                    Json::object(vec![
                        ("name", Json::Str("monster-lsp".into())),
                        ("version", Json::Str("0.2.0".into())),
                    ]),
                ),
            ]);
            vec![json_rpc_result(&id_val, result)]
        }
        "initialized" => {
            state.initialized = true;
            Vec::new()
        }
        "shutdown" => {
            state.shutdown_requested = true;
            let id_val = id.unwrap_or(Json::Null);
            vec![json_rpc_result(&id_val, Json::Null)]
        }
        "exit" => {
            state.should_exit = true;
            Vec::new()
        }
        "textDocument/didOpen" => {
            let Some(td) = params.and_then(|p| p.get("textDocument")) else {
                return Vec::new();
            };
            let Some(uri) = td.get("uri").and_then(|v| v.as_str()) else {
                return Vec::new();
            };
            let Some(text) = td.get("text").and_then(|v| v.as_str()) else {
                return Vec::new();
            };
            let version = td.get("version").and_then(|v| v.as_i64());

            let doc = analyze_document(uri.to_string(), text.to_string(), version);
            let notif = publish_diagnostics(&doc.uri, &doc.text, &doc.diags);
            state.documents.insert(uri.to_string(), doc);
            vec![notif]
        }
        "textDocument/didChange" => {
            let Some(td) = params.and_then(|p| p.get("textDocument")) else {
                return Vec::new();
            };
            let Some(uri) = td.get("uri").and_then(|v| v.as_str()) else {
                return Vec::new();
            };
            let version = td.get("version").and_then(|v| v.as_i64());
            let Some(changes) = params
                .and_then(|p| p.get("contentChanges"))
                .and_then(|c| c.as_array())
            else {
                return Vec::new();
            };

            let mut text = state
                .documents
                .get(uri)
                .map(|d| d.text.clone())
                .unwrap_or_default();

            for change in changes {
                if let Some(new_text) = change.get("text").and_then(|v| v.as_str()) {
                    if let Some(range) = change.get("range") {
                        text = apply_range_edit(&text, range, new_text);
                    } else {
                        text = new_text.to_string();
                    }
                }
            }

            let doc = analyze_document(uri.to_string(), text, version);
            let notif = publish_diagnostics(&doc.uri, &doc.text, &doc.diags);
            state.documents.insert(uri.to_string(), doc);
            vec![notif]
        }
        "textDocument/didClose" => {
            if let Some(uri) = params
                .and_then(|p| p.get("textDocument"))
                .and_then(|td| td.get("uri"))
                .and_then(|v| v.as_str())
            {
                state.documents.remove(uri);
                return vec![publish_diagnostics(uri, "", &DiagnosticBag::new())];
            }
            Vec::new()
        }
        "textDocument/hover" => {
            let id_val = id.unwrap_or(Json::Null);
            let uri = params
                .and_then(|p| p.get("textDocument"))
                .and_then(|td| td.get("uri"))
                .and_then(|v| v.as_str());
            let pos = params.and_then(|p| p.get("position"));
            let line = pos.and_then(|p| p.get("line")).and_then(|v| v.as_i64());
            let character = pos
                .and_then(|p| p.get("character"))
                .and_then(|v| v.as_i64());

            let result = match (uri, line, character) {
                (Some(u), Some(l), Some(c)) if l >= 0 && c >= 0 => {
                    if let Some(doc) = state.documents.get(u) {
                        compute_hover(doc, l as usize, c as usize)
                    } else {
                        Json::Null
                    }
                }
                _ => Json::Null,
            };
            vec![json_rpc_result(&id_val, result)]
        }
        "textDocument/formatting" => {
            let id_val = id.unwrap_or(Json::Null);
            let uri = params
                .and_then(|p| p.get("textDocument"))
                .and_then(|td| td.get("uri"))
                .and_then(|v| v.as_str());

            let result = match uri.and_then(|u| state.documents.get(u)) {
                Some(doc) => compute_formatting(&doc.text),
                None => Json::Array(Vec::new()),
            };
            vec![json_rpc_result(&id_val, result)]
        }
        _ => {
            if let Some(id_val) = id {
                vec![json_rpc_error(
                    &id_val,
                    -32601,
                    &format!("method not found: {}", method),
                )]
            } else {
                Vec::new()
            }
        }
    }
}

fn analyze_document(uri: String, text: String, version: Option<i64>) -> DocumentState {
    let (tokens, mut diags) = lexer::tokenize(&text);
    if diags.has_errors() {
        return DocumentState {
            uri,
            text,
            version,
            program: None,
            checked: None,
            diags,
        };
    }

    let (program, parse_diags) = parser::parse(&tokens);
    let parse_failed = parse_diags.has_errors();
    diags.extend(parse_diags);
    if parse_failed {
        return DocumentState {
            uri,
            text,
            version,
            program: Some(program),
            checked: None,
            diags,
        };
    }

    let (checked, check_diags) = checker::check(&program);
    diags.extend(check_diags);

    DocumentState {
        uri,
        text,
        version,
        program: Some(program),
        checked: Some(checked),
        diags,
    }
}

fn publish_diagnostics(uri: &str, text: &str, diags: &DiagnosticBag) -> String {
    let items: Vec<Json> = diags
        .items
        .iter()
        .map(|d| {
            let (sl, sc) = if d.span.line > 0 {
                (
                    d.span.line.saturating_sub(1),
                    d.span.col.saturating_sub(1),
                )
            } else if d.span.start <= text.len() && !text.is_empty() {
                offset_to_lsp_pos(text, d.span.start)
            } else {
                (0, 0)
            };

            let (el, ec) = if d.span.end_line > 0 {
                (
                    d.span.end_line.saturating_sub(1).max(sl),
                    d.span.end_col.saturating_sub(1),
                )
            } else if d.span.end <= text.len() && !text.is_empty() {
                offset_to_lsp_pos(text, d.span.end)
            } else {
                (sl, sc)
            };
            let ec = if el == sl && ec < sc { sc } else { ec };

            let severity = match d.severity {
                Severity::Error => 1,
                Severity::Warning => 2,
            };

            Json::object(vec![
                (
                    "range",
                    Json::object(vec![
                        (
                            "start",
                            Json::object(vec![
                                ("line", Json::Int(sl as i64)),
                                ("character", Json::Int(sc as i64)),
                            ]),
                        ),
                        (
                            "end",
                            Json::object(vec![
                                ("line", Json::Int(el as i64)),
                                ("character", Json::Int(ec as i64)),
                            ]),
                        ),
                    ]),
                ),
                ("severity", Json::Int(severity)),
                ("code", Json::Str(d.code.clone())),
                ("source", Json::Str("monster".into())),
                ("message", Json::Str(d.message.clone())),
            ])
        })
        .collect();

    let msg = Json::object(vec![
        ("jsonrpc", Json::Str("2.0".into())),
        (
            "method",
            Json::Str("textDocument/publishDiagnostics".into()),
        ),
        (
            "params",
            Json::object(vec![
                ("uri", Json::Str(uri.to_string())),
                ("diagnostics", Json::Array(items)),
            ]),
        ),
    ]);
    msg.to_string()
}

fn compute_formatting(text: &str) -> Json {
    match fmt::format_source(text) {
        Ok(formatted) => {
            if formatted == text {
                return Json::Array(Vec::new());
            }
            let (end_line, end_char) = offset_to_lsp_pos(text, text.len());
            let edit = Json::object(vec![
                (
                    "range",
                    Json::object(vec![
                        (
                            "start",
                            Json::object(vec![
                                ("line", Json::Int(0)),
                                ("character", Json::Int(0)),
                            ]),
                        ),
                        (
                            "end",
                            Json::object(vec![
                                ("line", Json::Int(end_line as i64)),
                                ("character", Json::Int(end_char as i64)),
                            ]),
                        ),
                    ]),
                ),
                ("newText", Json::Str(formatted)),
            ]);
            Json::Array(vec![edit])
        }
        Err(_) => Json::Array(Vec::new()),
    }
}

fn compute_hover(doc: &DocumentState, line: usize, character: usize) -> Json {
    let Some(checked) = &doc.checked else {
        return Json::Null;
    };
    let Some(offset) = lsp_pos_to_offset(&doc.text, line, character) else {
        return Json::Null;
    };

    let info = hover_text_at_offset(&doc.text, checked, offset);
    let Some(markdown) = info else {
        return Json::Null;
    };

    Json::object(vec![(
        "contents",
        Json::object(vec![
            ("kind", Json::Str("markdown".into())),
            ("value", Json::Str(markdown)),
        ]),
    )])
}

fn hover_text_at_offset(text: &str, checked: &CheckedProgram, offset: usize) -> Option<String> {
    let word_info = ident_at_offset(text, offset);

    // 1. Check if cursor is on a function/method declaration header or parameter.
    for item in &checked.program.items {
        match item {
            Item::Fn(f) if offset >= f.span.start && offset <= f.span.end => {
                if let Some(sig) = checked.functions.get(&f.name) {
                    if let Some(h) = check_fn_header_hover(f, sig, word_info, offset) {
                        return Some(h);
                    }
                }
            }
            Item::Impl(imp) if offset >= imp.span.start && offset <= imp.span.end => {
                let target_name = match &imp.target {
                    crate::ast::TypeExpr::Named { name, .. } => Some(name.clone()),
                    _ => None,
                };
                if let Some(tname) = target_name {
                    for m in &imp.methods {
                        if offset >= m.span.start && offset <= m.span.end {
                            if let Some(sig) = checked.methods.get(&(tname.clone(), m.name.clone()))
                            {
                                if let Some(h) = check_fn_header_hover(m, sig, word_info, offset) {
                                    return Some(h);
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // 2. Check method call targets whose span contains offset.
    if let Some((word, _, _)) = word_info {
        let mut best_method: Option<(usize, &(String, String))> = None;
        for (&(fid, s, e), target) in &checked.method_targets {
            if fid != 0 {
                continue;
            }
            if offset >= s && offset < e && target.1 == word {
                let len = e.saturating_sub(s);
                if best_method.map_or(true, |(best_len, _)| len < best_len) {
                    best_method = Some((len, target));
                }
            }
        }
        if let Some((_, (tname, mname))) = best_method {
            if let Some(sig) = checked.methods.get(&(tname.clone(), mname.clone())) {
                return Some(format!("```monster\n{}\n```", format_fn_sig(sig)));
            }
        }

        // 3. Check if cursor is on a Call's callee identifier referencing a top-level function.
        if let Some(callee_name) = find_call_callee_ident_at(&checked.program, offset) {
            if callee_name == word {
                if let Some(sig) = checked.functions.get(callee_name) {
                    return Some(format!("```monster\n{}\n```", format_fn_sig(sig)));
                }
            }
        }

        // 4. Check top-level types/items by identifier name if cursor is on a type declaration
        //    or type name (only when not shadowed by a tighter expression binding).
        let is_expr_ident = is_ident_expr_at(&checked.program, offset);
        if !is_expr_ident {
            if let Some(sig) = checked.functions.get(word) {
                return Some(format!("```monster\n{}\n```", format_fn_sig(sig)));
            }
            if let Some(s) = checked.structs.get(word) {
                let fields: Vec<String> = s
                    .fields
                    .iter()
                    .map(|(n, t)| format!("{}: {}", n, t.display_name()))
                    .collect();
                return Some(format!(
                    "```monster\nstruct {} {{ {} }}\n```",
                    s.name,
                    fields.join(", ")
                ));
            }
            if let Some(e) = checked.enums.get(word) {
                let vars: Vec<String> = e
                    .variants
                    .iter()
                    .map(|v| format_variant(v))
                    .collect();
                return Some(format!(
                    "```monster\nenum {} {{ {} }}\n```",
                    e.name,
                    vars.join(" | ")
                ));
            }
            if let Some(e) = checked.errors.get(word) {
                let vars: Vec<String> = e
                    .variants
                    .iter()
                    .map(|v| format_variant(v))
                    .collect();
                return Some(format!(
                    "```monster\nerror {} {{ {} }}\n```",
                    e.name,
                    vars.join(" | ")
                ));
            }
            if let Some(ta) = checked.type_aliases.get(word) {
                let d = if ta.distinct { "distinct " } else { "" };
                return Some(format!(
                    "```monster\ntype {} = {}{}\n```",
                    ta.name,
                    d,
                    ta.base.display_name()
                ));
            }
            if let Some(tr) = checked.traits.get(word) {
                return Some(format!("```monster\ntrait {}\n```", tr.name));
            }
        }
    }

    // 5. Find smallest AST node type containing `offset` in the entry document (`file_id == 0`).
    let mut best: Option<(usize, (u32, usize, usize), &Type)> = None;
    for (&(fid, s, e), ty) in &checked.node_types {
        if fid != 0 || *ty == Type::Unknown {
            continue;
        }
        let contains = if s == e {
            offset == s
        } else {
            offset >= s && offset < e
        };
        if contains {
            let len = e.saturating_sub(s);
            if best.map_or(true, |(best_len, _, _)| len < best_len) {
                best = Some((len, (fid, s, e), ty));
            }
        }
    }

    if let Some((_, span_key, ty)) = best {
        let mut type_str = ty.display_name();
        if let Some(err_ty) = checked.node_errors.get(&span_key) {
            type_str.push_str(&format!(" ! {}", err_ty.display_name()));
        }
        if let Some((word, _, _)) = word_info {
            return Some(format!("```monster\n{}: {}\n```", word, type_str));
        }
        return Some(format!("```monster\n{}\n```", type_str));
    }

    // 6. Fallback: if cursor is on an identifier matching a known function/type symbol.
    if let Some((word, _, _)) = word_info {
        if let Some(sig) = checked.functions.get(word) {
            return Some(format!("```monster\n{}\n```", format_fn_sig(sig)));
        }
        if let Some(s) = checked.structs.get(word) {
            let fields: Vec<String> = s
                .fields
                .iter()
                .map(|(n, t)| format!("{}: {}", n, t.display_name()))
                .collect();
            return Some(format!(
                "```monster\nstruct {} {{ {} }}\n```",
                s.name,
                fields.join(", ")
            ));
        }
    }

    None
}

fn check_fn_header_hover(
    f: &FnDecl,
    sig: &FnSig,
    word_info: Option<(&str, usize, usize)>,
    offset: usize,
) -> Option<String> {
    // Check if cursor is inside a parameter span.
    for p in &f.params {
        if offset >= p.span.start && offset < p.span.end {
            if p.name == "self" {
                let prefix = if p.is_mut { "mut self" } else { "self" };
                return Some(format!("```monster\n{}\n```", prefix));
            }
            if let Some((_, pty)) = sig.params.iter().find(|(n, _)| n == &p.name) {
                return Some(format!("```monster\n{}: {}\n```", p.name, pty.display_name()));
            }
        }
    }
    // If cursor is before body.span.start and on the function name.
    if offset < f.body.span.start {
        if let Some((word, _, _)) = word_info {
            if word == f.name {
                return Some(format!("```monster\n{}\n```", format_fn_sig(sig)));
            }
        }
    }
    None
}

fn format_variant(v: &crate::types::VariantInfo) -> String {
    if v.fields.is_empty() {
        v.name.clone()
    } else {
        let fs: Vec<String> = v
            .fields
            .iter()
            .map(|(n, t)| format!("{}: {}", n, t.display_name()))
            .collect();
        format!("{}({})", v.name, fs.join(", "))
    }
}

fn format_fn_sig(sig: &FnSig) -> String {
    let mut out = format!("fn {}", sig.name);
    if !sig.type_params.is_empty() {
        let tps: Vec<String> = sig
            .type_params
            .iter()
            .map(|(n, b)| match b {
                Some(bound) => format!("{}: {}", n, bound),
                None => n.clone(),
            })
            .collect();
        out.push_str(&format!("[{}]", tps.join(", ")));
    }
    out.push('(');
    let mut param_strs = Vec::new();
    match sig.self_mode {
        Some(SelfMode::Borrow) => param_strs.push("self".to_string()),
        Some(SelfMode::Mut) => param_strs.push("mut self".to_string()),
        None => {}
    }
    for (n, t) in &sig.params {
        param_strs.push(format!("{}: {}", n, t.display_name()));
    }
    out.push_str(&param_strs.join(", "));
    out.push_str(&format!(") -> {}", sig.ret.display_name()));
    if let Some(err) = &sig.err {
        out.push_str(&format!(" ! {}", err.display_name()));
    }
    if !sig.uses.is_empty() {
        let caps: Vec<&str> = sig.uses.iter().map(|s| s.as_str()).collect();
        out.push_str(&format!(" uses ({})", caps.join(", ")));
    }
    out
}

fn find_call_callee_ident_at<'a>(program: &'a Program, offset: usize) -> Option<&'a str> {
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                if let Some(n) = find_call_in_block(&f.body, offset) {
                    return Some(n);
                }
            }
            Item::Impl(imp) => {
                for m in &imp.methods {
                    if let Some(n) = find_call_in_block(&m.body, offset) {
                        return Some(n);
                    }
                }
            }
            Item::Test(t) => {
                if let Some(n) = find_call_in_block(&t.body, offset) {
                    return Some(n);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_call_in_block<'a>(block: &'a Block, offset: usize) -> Option<&'a str> {
    for stmt in &block.stmts {
        let found = match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetPattern { value, .. }
            | Stmt::Fail { value, .. }
            | Stmt::Expr(value) => find_call_in_expr(value, offset),
            Stmt::Assign { target, value, .. } => {
                find_call_in_expr(target, offset).or_else(|| find_call_in_expr(value, offset))
            }
            Stmt::Return { value: Some(v), .. } => find_call_in_expr(v, offset),
            Stmt::While { cond, body, .. } => {
                find_call_in_expr(cond, offset).or_else(|| find_call_in_block(body, offset))
            }
            Stmt::Loop { body, .. } => find_call_in_block(body, offset),
            Stmt::For { iter, body, .. } | Stmt::ForPattern { iter, body, .. } => {
                let in_iter = match iter {
                    crate::ast::ForIter::Range { start, end, .. } => {
                        find_call_in_expr(start, offset).or_else(|| find_call_in_expr(end, offset))
                    }
                    crate::ast::ForIter::Expr(e) => find_call_in_expr(e, offset),
                };
                in_iter.or_else(|| find_call_in_block(body, offset))
            }
            _ => None,
        };
        if found.is_some() {
            return found;
        }
    }
    None
}

fn find_call_in_expr<'a>(expr: &'a Expr, offset: usize) -> Option<&'a str> {
    if offset < expr.span.start || offset >= expr.span.end {
        return None;
    }
    match &expr.kind {
        ExprKind::Call { callee, args, .. } => {
            if let ExprKind::Ident(name) = &callee.kind {
                if offset >= callee.span.start && offset < callee.span.end {
                    return Some(name.as_str());
                }
            }
            find_call_in_expr(callee, offset)
                .or_else(|| args.iter().find_map(|a| find_call_in_expr(a, offset)))
        }
        ExprKind::List(es) | ExprKind::Tuple(es) | ExprKind::Set(es) => {
            es.iter().find_map(|e| find_call_in_expr(e, offset))
        }
        ExprKind::Map(entries) => entries
            .iter()
            .find_map(|(k, v)| find_call_in_expr(k, offset).or_else(|| find_call_in_expr(v, offset))),
        ExprKind::StructLit { fields, .. } => {
            fields.iter().find_map(|(_, e)| find_call_in_expr(e, offset))
        }
        ExprKind::Field { base, .. }
        | ExprKind::TupleIndex { base, .. }
        | ExprKind::Unary { expr: base, .. }
        | ExprKind::Try(base)
        | ExprKind::Spawn { expr: base } => find_call_in_expr(base, offset),
        ExprKind::FStr(parts) => parts.iter().find_map(|p| match p {
            FStrPart::Literal(_) => None,
            FStrPart::Expr(e) => find_call_in_expr(e, offset),
        }),
        ExprKind::Index { base, index } => {
            find_call_in_expr(base, offset).or_else(|| find_call_in_expr(index, offset))
        }
        ExprKind::IndexMulti { base, indices } => find_call_in_expr(base, offset)
            .or_else(|| indices.iter().find_map(|i| find_call_in_expr(i, offset))),
        ExprKind::Slice {
            base,
            start,
            end,
            step,
        } => find_call_in_expr(base, offset)
            .or_else(|| start.as_ref().and_then(|s| find_call_in_expr(s, offset)))
            .or_else(|| end.as_ref().and_then(|e| find_call_in_expr(e, offset)))
            .or_else(|| step.as_ref().and_then(|st| find_call_in_expr(st, offset))),
        ExprKind::Binary { left, right, .. } => {
            find_call_in_expr(left, offset).or_else(|| find_call_in_expr(right, offset))
        }
        ExprKind::Catch { expr, handler, .. } => {
            find_call_in_expr(expr, offset).or_else(|| find_call_in_block(handler, offset))
        }
        ExprKind::NullCoalesce { expr, fallback } => {
            find_call_in_expr(expr, offset).or_else(|| find_call_in_expr(fallback, offset))
        }
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => find_call_in_expr(cond, offset)
            .or_else(|| find_call_in_block(then_block, offset))
            .or_else(|| {
                else_block
                    .as_ref()
                    .and_then(|b| find_call_in_block(b, offset))
            }),
        ExprKind::Match { scrutinee, arms } => find_call_in_expr(scrutinee, offset)
            .or_else(|| arms.iter().find_map(|a| find_call_in_expr(&a.body, offset))),
        ExprKind::With { overrides, body } => overrides
            .iter()
            .flat_map(|o| o.args.iter())
            .find_map(|a| find_call_in_expr(a, offset))
            .or_else(|| find_call_in_block(body, offset)),
        ExprKind::Scope { body } | ExprKind::Block(body) => find_call_in_block(body, offset),
        _ => None,
    }
}

fn is_ident_expr_at(program: &Program, offset: usize) -> bool {
    for item in &program.items {
        let found = match item {
            Item::Fn(f) => offset >= f.body.span.start && offset < f.body.span.end,
            Item::Impl(imp) => imp
                .methods
                .iter()
                .any(|m| offset >= m.body.span.start && offset < m.body.span.end),
            Item::Test(t) => offset >= t.body.span.start && offset < t.body.span.end,
            _ => false,
        };
        if found {
            return true;
        }
    }
    false
}

fn ident_at_offset(text: &str, offset: usize) -> Option<(&str, usize, usize)> {
    let bytes = text.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let mut idx = offset.min(bytes.len());
    if idx == bytes.len() || !is_ident_char(bytes[idx]) {
        if idx > 0 && is_ident_char(bytes[idx - 1]) {
            idx -= 1;
        } else {
            return None;
        }
    }
    let mut start = idx;
    while start > 0 && is_ident_char(bytes[start - 1]) {
        start -= 1;
    }
    let mut end = idx + 1;
    while end < bytes.len() && is_ident_char(bytes[end]) {
        end += 1;
    }
    let slice = text.get(start..end)?;
    if slice.bytes().next().map_or(false, |b| b.is_ascii_digit()) {
        return None;
    }
    Some((slice, start, end))
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn lsp_pos_to_offset(text: &str, target_line: usize, target_utf16_col: usize) -> Option<usize> {
    let mut cur_line = 0usize;
    let mut line_start = 0usize;
    if target_line > 0 {
        for (i, ch) in text.char_indices() {
            if ch == '\n' {
                cur_line += 1;
                if cur_line == target_line {
                    line_start = i + 1;
                    break;
                }
            }
        }
        if cur_line != target_line {
            return None;
        }
    }

    let mut utf16 = 0usize;
    let mut offset = line_start;
    for (rel, ch) in text[line_start..].char_indices() {
        if ch == '\n' {
            offset = line_start + rel;
            return Some(offset);
        }
        if utf16 >= target_utf16_col {
            offset = line_start + rel;
            return Some(offset);
        }
        utf16 += ch.len_utf16();
        offset = line_start + rel + ch.len_utf8();
    }
    Some(offset)
}

fn offset_to_lsp_pos(text: &str, target_offset: usize) -> (usize, usize) {
    let clamped = target_offset.min(text.len());
    let mut line = 0usize;
    let mut col_utf16 = 0usize;
    for (i, ch) in text.char_indices() {
        if i >= clamped {
            break;
        }
        if ch == '\n' {
            line += 1;
            col_utf16 = 0;
        } else {
            col_utf16 += ch.len_utf16();
        }
    }
    (line, col_utf16)
}

fn apply_range_edit(text: &str, range: &Json, replacement: &str) -> String {
    let start_line = range
        .get("start")
        .and_then(|s| s.get("line"))
        .and_then(|v| v.as_i64())
        .unwrap_or(0)
        .max(0) as usize;
    let start_char = range
        .get("start")
        .and_then(|s| s.get("character"))
        .and_then(|v| v.as_i64())
        .unwrap_or(0)
        .max(0) as usize;
    let end_line = range
        .get("end")
        .and_then(|s| s.get("line"))
        .and_then(|v| v.as_i64())
        .unwrap_or(0)
        .max(0) as usize;
    let end_char = range
        .get("end")
        .and_then(|s| s.get("character"))
        .and_then(|v| v.as_i64())
        .unwrap_or(0)
        .max(0) as usize;

    let start_off = lsp_pos_to_offset(text, start_line, start_char).unwrap_or(text.len());
    let end_off = lsp_pos_to_offset(text, end_line, end_char)
        .unwrap_or(text.len())
        .max(start_off);

    let mut out = String::with_capacity(text.len() + replacement.len());
    out.push_str(&text[..start_off]);
    out.push_str(replacement);
    out.push_str(&text[end_off..]);
    out
}

fn json_rpc_result(id: &Json, result: Json) -> String {
    Json::object(vec![
        ("jsonrpc", Json::Str("2.0".into())),
        ("id", id.clone()),
        ("result", result),
    ])
    .to_string()
}

fn json_rpc_error(id: &Json, code: i64, message: &str) -> String {
    Json::object(vec![
        ("jsonrpc", Json::Str("2.0".into())),
        ("id", id.clone()),
        (
            "error",
            Json::object(vec![
                ("code", Json::Int(code)),
                ("message", Json::Str(message.to_string())),
            ]),
        ),
    ])
    .to_string()
}

// ============================================================================
// Minimal RFC 8259 JSON parser & serializer (zero external dependencies)
// ============================================================================

#[derive(Debug, Clone, PartialEq)]
enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Array(Vec<Json>),
    Object(BTreeMap<String, Json>),
}

impl Json {
    fn object(entries: Vec<(&str, Json)>) -> Self {
        let mut map = BTreeMap::new();
        for (k, v) in entries {
            map.insert(k.to_string(), v);
        }
        Json::Object(map)
    }

    fn as_object(&self) -> Option<&BTreeMap<String, Json>> {
        match self {
            Json::Object(m) => Some(m),
            _ => None,
        }
    }

    fn as_array(&self) -> Option<&[Json]> {
        match self {
            Json::Array(a) => Some(a),
            _ => None,
        }
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    fn as_i64(&self) -> Option<i64> {
        match self {
            Json::Int(i) => Some(*i),
            Json::Float(f) => Some(*f as i64),
            _ => None,
        }
    }

    fn get(&self, key: &str) -> Option<&Json> {
        self.as_object()?.get(key)
    }
}

impl std::fmt::Display for Json {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Json::Null => f.write_str("null"),
            Json::Bool(b) => write!(f, "{}", b),
            Json::Int(i) => write!(f, "{}", i),
            Json::Float(v) => {
                if v.is_finite() {
                    write!(f, "{}", v)
                } else {
                    f.write_str("null")
                }
            }
            Json::Str(s) => {
                f.write_str("\"")?;
                for ch in s.chars() {
                    match ch {
                        '"' => f.write_str("\\\"")?,
                        '\\' => f.write_str("\\\\")?,
                        '\n' => f.write_str("\\n")?,
                        '\r' => f.write_str("\\r")?,
                        '\t' => f.write_str("\\t")?,
                        '\x08' => f.write_str("\\b")?,
                        '\x0c' => f.write_str("\\f")?,
                        c if (c as u32) < 0x20 => write!(f, "\\u{:04x}", c as u32)?,
                        c => write!(f, "{}", c)?,
                    }
                }
                f.write_str("\"")
            }
            Json::Array(arr) => {
                f.write_str("[")?;
                for (i, item) in arr.iter().enumerate() {
                    if i > 0 {
                        f.write_str(",")?;
                    }
                    write!(f, "{}", item)?;
                }
                f.write_str("]")
            }
            Json::Object(map) => {
                f.write_str("{")?;
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        f.write_str(",")?;
                    }
                    write!(f, "{}:{}", Json::Str(k.clone()), v)?;
                }
                f.write_str("}")
            }
        }
    }
}

mod json {
    use super::Json;
    use std::collections::BTreeMap;

    pub(super) fn parse(input: &str) -> Result<Json, String> {
        let mut p = Parser {
            bytes: input.as_bytes(),
            pos: 0,
        };
        p.skip_ws();
        let val = p.parse_value()?;
        p.skip_ws();
        if p.pos != p.bytes.len() {
            return Err(format!("trailing characters at byte {}", p.pos));
        }
        Ok(val)
    }

    struct Parser<'a> {
        bytes: &'a [u8],
        pos: usize,
    }

    impl<'a> Parser<'a> {
        fn peek(&self) -> Option<u8> {
            self.bytes.get(self.pos).copied()
        }

        fn skip_ws(&mut self) {
            while let Some(b) = self.peek() {
                if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }

        fn parse_value(&mut self) -> Result<Json, String> {
            self.skip_ws();
            let Some(b) = self.peek() else {
                return Err("unexpected end of input".to_string());
            };
            match b {
                b'n' => {
                    self.expect_bytes(b"null")?;
                    Ok(Json::Null)
                }
                b't' => {
                    self.expect_bytes(b"true")?;
                    Ok(Json::Bool(true))
                }
                b'f' => {
                    self.expect_bytes(b"false")?;
                    Ok(Json::Bool(false))
                }
                b'"' => Ok(Json::Str(self.parse_string()?)),
                b'[' => self.parse_array(),
                b'{' => self.parse_object(),
                b'-' | b'0'..=b'9' => self.parse_number(),
                other => Err(format!("unexpected byte `{}` at {}", other as char, self.pos)),
            }
        }

        fn expect_bytes(&mut self, expected: &[u8]) -> Result<(), String> {
            if self.bytes.get(self.pos..self.pos + expected.len()) == Some(expected) {
                self.pos += expected.len();
                Ok(())
            } else {
                Err(format!(
                    "expected `{}` at byte {}",
                    String::from_utf8_lossy(expected),
                    self.pos
                ))
            }
        }

        fn parse_string(&mut self) -> Result<String, String> {
            if self.peek() != Some(b'"') {
                return Err(format!("expected `\"` at {}", self.pos));
            }
            self.pos += 1;
            let mut out = String::new();
            while let Some(b) = self.peek() {
                if b == b'"' {
                    self.pos += 1;
                    return Ok(out);
                }
                if b == b'\\' {
                    self.pos += 1;
                    let esc = self
                        .peek()
                        .ok_or_else(|| "unterminated escape in string".to_string())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\x08'),
                        b'f' => out.push('\x0c'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            if (0xD800..=0xDBFF).contains(&code) {
                                if self.bytes.get(self.pos..self.pos + 2) == Some(b"\\u") {
                                    self.pos += 2;
                                    let low = self.parse_hex4()?;
                                    if (0xDC00..=0xDFFF).contains(&low) {
                                        let combined = 0x10000
                                            + (((code as u32 - 0xD800) << 10)
                                                | (low as u32 - 0xDC00));
                                        let ch = char::from_u32(combined)
                                            .ok_or_else(|| "invalid unicode surrogate".to_string())?;
                                        out.push(ch);
                                        continue;
                                    }
                                }
                                return Err("unpaired high surrogate in string".to_string());
                            }
                            let ch = char::from_u32(code as u32)
                                .ok_or_else(|| "invalid unicode scalar in string".to_string())?;
                            out.push(ch);
                        }
                        other => {
                            return Err(format!("invalid escape `\\{}`", other as char));
                        }
                    }
                } else {
                    let rest = std::str::from_utf8(&self.bytes[self.pos..])
                        .map_err(|_| "invalid UTF-8 in JSON string".to_string())?;
                    let ch = rest
                        .chars()
                        .next()
                        .ok_or_else(|| "unterminated string".to_string())?;
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
            Err("unterminated JSON string".to_string())
        }

        fn parse_hex4(&mut self) -> Result<u16, String> {
            let slice = self
                .bytes
                .get(self.pos..self.pos + 4)
                .ok_or_else(|| "incomplete \\u escape".to_string())?;
            let s = std::str::from_utf8(slice).map_err(|_| "invalid \\u escape".to_string())?;
            let val = u16::from_str_radix(s, 16)
                .map_err(|_| format!("invalid hex in \\u escape: {}", s))?;
            self.pos += 4;
            Ok(val)
        }

        fn parse_number(&mut self) -> Result<Json, String> {
            let start = self.pos;
            if self.peek() == Some(b'-') {
                self.pos += 1;
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
            let mut is_float = false;
            if self.peek() == Some(b'.') {
                is_float = true;
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            if matches!(self.peek(), Some(b'e' | b'E')) {
                is_float = true;
                self.pos += 1;
                if matches!(self.peek(), Some(b'+' | b'-')) {
                    self.pos += 1;
                }
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            let raw = std::str::from_utf8(&self.bytes[start..self.pos])
                .map_err(|_| "invalid number".to_string())?;
            if is_float {
                let f = raw
                    .parse::<f64>()
                    .map_err(|_| format!("invalid float `{}`", raw))?;
                Ok(Json::Float(f))
            } else {
                let i = raw
                    .parse::<i64>()
                    .map_err(|_| format!("invalid integer `{}`", raw))?;
                Ok(Json::Int(i))
            }
        }

        fn parse_array(&mut self) -> Result<Json, String> {
            self.pos += 1; // '['
            let mut items = Vec::new();
            self.skip_ws();
            if self.peek() == Some(b']') {
                self.pos += 1;
                return Ok(Json::Array(items));
            }
            loop {
                items.push(self.parse_value()?);
                self.skip_ws();
                match self.peek() {
                    Some(b',') => self.pos += 1,
                    Some(b']') => {
                        self.pos += 1;
                        return Ok(Json::Array(items));
                    }
                    _ => return Err(format!("expected `,` or `]` in array at {}", self.pos)),
                }
            }
        }

        fn parse_object(&mut self) -> Result<Json, String> {
            self.pos += 1; // '{'
            let mut map = BTreeMap::new();
            self.skip_ws();
            if self.peek() == Some(b'}') {
                self.pos += 1;
                return Ok(Json::Object(map));
            }
            loop {
                self.skip_ws();
                let key = self.parse_string()?;
                self.skip_ws();
                if self.peek() != Some(b':') {
                    return Err(format!("expected `:` after object key at {}", self.pos));
                }
                self.pos += 1;
                let val = self.parse_value()?;
                map.insert(key, val);
                self.skip_ws();
                match self.peek() {
                    Some(b',') => self.pos += 1,
                    Some(b'}') => {
                        self.pos += 1;
                        return Ok(Json::Object(map));
                    }
                    _ => return Err(format!("expected `,` or `}}` in object at {}", self.pos)),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn initialize_and_shutdown_exit() {
        let mut state = LspState::new();
        let init_req = r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#;
        let out = handle_message(&mut state, init_req);
        assert_eq!(out.len(), 1);
        let parsed = json::parse(&out[0]).unwrap();
        let caps = parsed.get("result").unwrap().get("capabilities").unwrap();
        assert_eq!(caps.get("textDocumentSync").unwrap().as_i64(), Some(1));
        assert_eq!(caps.get("hoverProvider"), Some(&Json::Bool(true)));
        assert_eq!(
            caps.get("documentFormattingProvider"),
            Some(&Json::Bool(true))
        );

        let inited = r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#;
        assert!(handle_message(&mut state, inited).is_empty());
        assert!(state.initialized);

        let shutdown = r#"{"jsonrpc":"2.0","id":2,"method":"shutdown"}"#;
        let sout = handle_message(&mut state, shutdown);
        assert_eq!(sout.len(), 1);
        assert!(state.shutdown_requested);

        let exit = r#"{"jsonrpc":"2.0","method":"exit"}"#;
        assert!(handle_message(&mut state, exit).is_empty());
        assert!(state.should_exit);
    }

    #[test]
    fn did_open_and_did_change_publish_diagnostics() {
        let mut state = LspState::new();
        let bad_src = "fn bad() -> Int {\n    \"not an int\"\n}\n";
        let open_req = Json::object(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("textDocument/didOpen".into())),
            (
                "params",
                Json::object(vec![(
                    "textDocument",
                    Json::object(vec![
                        ("uri", Json::Str("file:///test.mon".into())),
                        ("languageId", Json::Str("monster".into())),
                        ("version", Json::Int(1)),
                        ("text", Json::Str(bad_src.into())),
                    ]),
                )]),
            ),
        ])
        .to_string();

        let out = handle_message(&mut state, &open_req);
        assert_eq!(out.len(), 1);
        let notif = json::parse(&out[0]).unwrap();
        assert_eq!(
            notif.get("method").and_then(|v| v.as_str()),
            Some("textDocument/publishDiagnostics")
        );
        let diags = notif
            .get("params")
            .unwrap()
            .get("diagnostics")
            .unwrap()
            .as_array()
            .unwrap();
        assert!(!diags.is_empty(), "expected type error diagnostic");
        assert_eq!(diags[0].get("severity").and_then(|v| v.as_i64()), Some(1));
        assert!(diags[0].get("code").and_then(|v| v.as_str()).is_some());

        // Fix the document via didChange and confirm diagnostics clear
        let good_src = "fn good() -> Int {\n    42\n}\n";
        let change_req = Json::object(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("textDocument/didChange".into())),
            (
                "params",
                Json::object(vec![
                    (
                        "textDocument",
                        Json::object(vec![
                            ("uri", Json::Str("file:///test.mon".into())),
                            ("version", Json::Int(2)),
                        ]),
                    ),
                    (
                        "contentChanges",
                        Json::Array(vec![Json::object(vec![(
                            "text",
                            Json::Str(good_src.into()),
                        )])]),
                    ),
                ]),
            ),
        ])
        .to_string();

        let out2 = handle_message(&mut state, &change_req);
        assert_eq!(out2.len(), 1);
        let notif2 = json::parse(&out2[0]).unwrap();
        let diags2 = notif2
            .get("params")
            .unwrap()
            .get("diagnostics")
            .unwrap()
            .as_array()
            .unwrap();
        assert!(diags2.is_empty(), "expected clean diagnostics after fix");
    }

    #[test]
    fn hover_returns_function_signature_err_uses_and_var_type() {
        let mut state = LspState::new();
        let src = "error MyErr {\n    Boom\n}\n\nfn greet(name: Str) -> Int ! MyErr uses (Io) {\n    Io.println(name)\n    10\n}\n\nfn main() -> Int ! MyErr uses (Io) {\n    let x = greet(\"hi\")?\n    x\n}\n";
        let open_req = Json::object(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("textDocument/didOpen".into())),
            (
                "params",
                Json::object(vec![(
                    "textDocument",
                    Json::object(vec![
                        ("uri", Json::Str("file:///hover.mon".into())),
                        ("version", Json::Int(1)),
                        ("text", Json::Str(src.into())),
                    ]),
                )]),
            ),
        ])
        .to_string();
        let _ = handle_message(&mut state, &open_req);

        // Hover over `greet` in `let x = greet("hi")?` (line 10, col 13)
        let hover_fn = Json::object(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(10)),
            ("method", Json::Str("textDocument/hover".into())),
            (
                "params",
                Json::object(vec![
                    (
                        "textDocument",
                        Json::object(vec![("uri", Json::Str("file:///hover.mon".into()))]),
                    ),
                    (
                        "position",
                        Json::object(vec![
                            ("line", Json::Int(10)),
                            ("character", Json::Int(13)),
                        ]),
                    ),
                ]),
            ),
        ])
        .to_string();
        let hout = handle_message(&mut state, &hover_fn);
        assert_eq!(hout.len(), 1);
        let hjson = json::parse(&hout[0]).unwrap();
        let val = hjson
            .get("result")
            .unwrap()
            .get("contents")
            .unwrap()
            .get("value")
            .unwrap()
            .as_str()
            .unwrap();
        assert!(val.contains("fn greet(name: Str) -> Int"), "got: {}", val);
        assert!(val.contains("! MyErr"), "got: {}", val);
        assert!(val.contains("uses (Io)"), "got: {}", val);

        // Hover over `x` on line 11, col 4
        let hover_var = Json::object(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(11)),
            ("method", Json::Str("textDocument/hover".into())),
            (
                "params",
                Json::object(vec![
                    (
                        "textDocument",
                        Json::object(vec![("uri", Json::Str("file:///hover.mon".into()))]),
                    ),
                    (
                        "position",
                        Json::object(vec![
                            ("line", Json::Int(11)),
                            ("character", Json::Int(4)),
                        ]),
                    ),
                ]),
            ),
        ])
        .to_string();
        let vout = handle_message(&mut state, &hover_var);
        let vjson = json::parse(&vout[0]).unwrap();
        let vval = vjson
            .get("result")
            .unwrap()
            .get("contents")
            .unwrap()
            .get("value")
            .unwrap()
            .as_str()
            .unwrap();
        assert!(vval.contains("Int"), "got: {}", vval);
    }

    #[test]
    fn formatting_returns_full_document_edit() {
        let mut state = LspState::new();
        let messy = "fn   add( a:Int,b : Int )->Int{\na+b\n}\n";
        let open_req = Json::object(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("textDocument/didOpen".into())),
            (
                "params",
                Json::object(vec![(
                    "textDocument",
                    Json::object(vec![
                        ("uri", Json::Str("file:///fmt.mon".into())),
                        ("version", Json::Int(1)),
                        ("text", Json::Str(messy.into())),
                    ]),
                )]),
            ),
        ])
        .to_string();
        let _ = handle_message(&mut state, &open_req);

        let fmt_req = Json::object(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(20)),
            ("method", Json::Str("textDocument/formatting".into())),
            (
                "params",
                Json::object(vec![(
                    "textDocument",
                    Json::object(vec![("uri", Json::Str("file:///fmt.mon".into()))]),
                )]),
            ),
        ])
        .to_string();
        let fout = handle_message(&mut state, &fmt_req);
        assert_eq!(fout.len(), 1);
        let fjson = json::parse(&fout[0]).unwrap();
        let edits = fjson.get("result").unwrap().as_array().unwrap();
        assert_eq!(edits.len(), 1);
        let new_text = edits[0].get("newText").unwrap().as_str().unwrap();
        assert_eq!(
            new_text,
            "fn add(a: Int, b: Int) -> Int {\n    a + b\n}\n"
        );
    }

    #[test]
    fn lsp_stdio_framing_roundtrip() {
        let req = r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#;
        let framed = format!("Content-Length: {}\r\n\r\n{}", req.len(), req);
        let mut reader = BufReader::new(framed.as_bytes());
        let body = read_lsp_message(&mut reader).unwrap().unwrap();
        assert_eq!(body, req);
        assert!(read_lsp_message(&mut reader).unwrap().is_none());
    }

    #[test]
    fn did_close_and_error_responses() {
        let mut state = LspState::new();
        let bad_json = "{not valid json";
        let err_out = handle_message(&mut state, bad_json);
        assert_eq!(err_out.len(), 1);
        let err_parsed = json::parse(&err_out[0]).unwrap();
        assert_eq!(
            err_parsed
                .get("error")
                .unwrap()
                .get("code")
                .unwrap()
                .as_i64(),
            Some(-32700)
        );

        let unknown_req = r#"{"jsonrpc":"2.0","id":99,"method":"custom/unknown"}"#;
        let u_out = handle_message(&mut state, unknown_req);
        let u_parsed = json::parse(&u_out[0]).unwrap();
        assert_eq!(
            u_parsed.get("error").unwrap().get("code").unwrap().as_i64(),
            Some(-32601)
        );

        // Open and close a document
        let open_req = r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///c.mon","version":1,"text":"fn f() -> Int { 1 }\n"}}}"#;
        let _ = handle_message(&mut state, open_req);
        assert!(state.documents.contains_key("file:///c.mon"));

        let close_req = r#"{"jsonrpc":"2.0","method":"textDocument/didClose","params":{"textDocument":{"uri":"file:///c.mon"}}}"#;
        let close_out = handle_message(&mut state, close_req);
        assert_eq!(close_out.len(), 1);
        assert!(!state.documents.contains_key("file:///c.mon"));
    }

    #[test]
    fn hover_on_fn_header_and_param() {
        let mut state = LspState::new();
        let src = "fn mul(lhs: Int, rhs: Int) -> Int {\n    lhs * rhs\n}\n";
        let open_req = Json::object(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("textDocument/didOpen".into())),
            (
                "params",
                Json::object(vec![(
                    "textDocument",
                    Json::object(vec![
                        ("uri", Json::Str("file:///hdr.mon".into())),
                        ("version", Json::Int(1)),
                        ("text", Json::Str(src.into())),
                    ]),
                )]),
            ),
        ])
        .to_string();
        let _ = handle_message(&mut state, &open_req);

        // Hover on `mul` at (0, 3)
        let req_fn = r#"{"jsonrpc":"2.0","id":1,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///hdr.mon"},"position":{"line":0,"character":4}}}"#;
        let out_fn = handle_message(&mut state, req_fn);
        let val_fn = json::parse(&out_fn[0])
            .unwrap()
            .get("result")
            .unwrap()
            .get("contents")
            .unwrap()
            .get("value")
            .unwrap()
            .as_str()
            .unwrap()
            .to_string();
        assert!(val_fn.contains("fn mul(lhs: Int, rhs: Int) -> Int"), "got: {}", val_fn);

        // Hover on `lhs` param at (0, 8)
        let req_param = r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///hdr.mon"},"position":{"line":0,"character":8}}}"#;
        let out_param = handle_message(&mut state, req_param);
        let val_param = json::parse(&out_param[0])
            .unwrap()
            .get("result")
            .unwrap()
            .get("contents")
            .unwrap()
            .get("value")
            .unwrap()
            .as_str()
            .unwrap()
            .to_string();
        assert!(val_param.contains("lhs: Int"), "got: {}", val_param);
    }
}
