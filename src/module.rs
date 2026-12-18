use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::ast::*;
use crate::diag::{Diagnostic, DiagnosticBag};
use crate::span::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Manifest {
    pub name: String,
    pub version: String,
    pub entry: String,
}

/// Parse `monster.toml` inside `dir`, extracting `name`, `version`, and `entry`.
pub fn load_manifest(dir: &Path) -> Result<Manifest, String> {
    let manifest_path = dir.join("monster.toml");
    let content = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("could not read `{}`: {}", manifest_path.display(), e))?;

    let mut name: Option<String> = None;
    let mut version: Option<String> = None;
    let mut entry: Option<String> = None;
    let mut current_section: Option<String> = None;

    for (idx, raw_line) in content.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }

        if line.starts_with('[') {
            let header = strip_toml_comment(line);
            if !header.ends_with(']') {
                return Err(format!(
                    "{}:{}: invalid section header `{}`",
                    manifest_path.display(),
                    line_no,
                    line
                ));
            }
            let sec = header[1..header.len() - 1].trim().to_string();
            current_section = Some(sec);
            continue;
        }

        // Only read keys from top-level or [package] / [project].
        let in_root_section = matches!(
            current_section.as_deref(),
            None | Some("package") | Some("project")
        );
        if !in_root_section {
            continue;
        }

        let Some((raw_key, raw_val)) = line.split_once('=') else {
            return Err(format!(
                "{}:{}: expected `key = value`, found `{}`",
                manifest_path.display(),
                line_no,
                line
            ));
        };
        let key = raw_key.trim();
        if key.is_empty() {
            return Err(format!(
                "{}:{}: empty key in assignment",
                manifest_path.display(),
                line_no
            ));
        }
        let val = parse_toml_string(raw_val).map_err(|e| {
            format!("{}:{}: {}", manifest_path.display(), line_no, e)
        })?;

        match key {
            "name" => name = Some(val),
            "version" => version = Some(val),
            "entry" => entry = Some(val),
            _ => {}
        }
    }

    let name = name.ok_or_else(|| {
        format!(
            "missing required key `name` in `{}`",
            manifest_path.display()
        )
    })?;
    let entry = entry.ok_or_else(|| {
        format!(
            "missing required key `entry` in `{}`",
            manifest_path.display()
        )
    })?;
    let version = version.unwrap_or_else(|| "0.1.0".to_string());

    Ok(Manifest {
        name,
        version,
        entry,
    })
}

fn strip_toml_comment(s: &str) -> &str {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for (i, ch) in s.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if in_double {
            if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
        } else if in_single {
            if ch == '\'' {
                in_single = false;
            }
        } else {
            match ch {
                '"' => in_double = true,
                '\'' => in_single = true,
                '#' => return s[..i].trim(),
                _ => {}
            }
        }
    }
    s.trim()
}

fn parse_toml_string(raw: &str) -> Result<String, String> {
    let s = raw.trim_start();
    if let Some(rest) = s.strip_prefix('"') {
        let mut out = String::new();
        let mut chars = rest.char_indices();
        while let Some((i, ch)) = chars.next() {
            match ch {
                '"' => {
                    let trailing = rest[i + 1..].trim();
                    if !trailing.is_empty() && !trailing.starts_with('#') {
                        return Err(format!("unexpected trailing tokens `{}`", trailing));
                    }
                    return Ok(out);
                }
                '\\' => {
                    let Some((_, esc)) = chars.next() else {
                        return Err("unterminated escape sequence".to_string());
                    };
                    match esc {
                        '"' => out.push('"'),
                        '\\' => out.push('\\'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        other => {
                            out.push('\\');
                            out.push(other);
                        }
                    }
                }
                other => out.push(other),
            }
        }
        Err("unterminated double-quoted string".to_string())
    } else if let Some(rest) = s.strip_prefix('\'') {
        if let Some(end) = rest.find('\'') {
            let trailing = rest[end + 1..].trim();
            if !trailing.is_empty() && !trailing.starts_with('#') {
                return Err(format!("unexpected trailing tokens `{}`", trailing));
            }
            Ok(rest[..end].to_string())
        } else {
            Err("unterminated single-quoted string".to_string())
        }
    } else {
        Err(format!("expected quoted string value, found `{}`", s))
    }
}

#[derive(Debug, Clone)]
struct ParsedModule {
    program: Program,
    pub_syms: HashSet<String>,
    priv_syms: HashSet<String>,
    imports: Vec<ImportTarget>,
}

#[derive(Debug, Clone)]
struct ImportTarget {
    alias: Option<String>,
    canon_path: PathBuf,
    display_path: String,
}

struct ModuleLoader {
    cache: HashMap<PathBuf, ParsedModule>,
    visiting: Vec<PathBuf>,
    emitted_keys: HashSet<(PathBuf, Option<String>)>,
    emitted_tests: HashSet<PathBuf>,
    next_priv_id: usize,
    next_file_id: u32,
    merged_items: Vec<Item>,
    diags: DiagnosticBag,
}

impl ModuleLoader {
    fn new() -> Self {
        Self {
            cache: HashMap::new(),
            visiting: Vec::new(),
            emitted_keys: HashSet::new(),
            emitted_tests: HashSet::new(),
            next_priv_id: 1,
            next_file_id: 0,
            merged_items: Vec::new(),
            diags: DiagnosticBag::new(),
        }
    }

    fn alloc_file_id(&mut self) -> u32 {
        let id = self.next_file_id;
        self.next_file_id += 1;
        id
    }

    fn alloc_priv_prefix(&mut self) -> String {
        let id = self.next_priv_id;
        self.next_priv_id += 1;
        format!("__mod_{}__", id)
    }

    fn load_entry(&mut self, entry_file: &Path) {
        let canon = match fs::canonicalize(entry_file) {
            Ok(p) => p,
            Err(e) => {
                self.diags.push(Diagnostic::error(
                    "E0502",
                    "missing-module",
                    Span::default(),
                    format!("could not read entry file `{}`: {}", entry_file.display(), e),
                ));
                return;
            }
        };

        if let Some(parsed) = self.load_module(&canon, entry_file) {
            self.emit_module(&canon, &parsed, None, true);
        }
    }

    /// Parse a module (and recursively resolve its imports) if not yet cached.
    /// Does not emit items yet; returns a clone of the `ParsedModule` (with its
    /// own imports resolved in `imports`).
    fn load_module(&mut self, canon_path: &Path, display_path: &Path) -> Option<ParsedModule> {
        if let Some(cached) = self.cache.get(canon_path) {
            return Some(cached.clone());
        }

        if self.visiting.contains(&canon_path.to_path_buf()) {
            // Cycle detected at call site; handled by caller with import span.
            return None;
        }

        let src = match fs::read_to_string(canon_path) {
            Ok(s) => s,
            Err(e) => {
                self.diags.push(Diagnostic::error(
                    "E0502",
                    "missing-module",
                    Span::default(),
                    format!("could not read `{}`: {}", display_path.display(), e),
                ));
                return None;
            }
        };

        let file_id = self.alloc_file_id();
        let (tokens, lex_diags) = crate::lexer::tokenize_in_file(&src, file_id);
        let lex_failed = lex_diags.has_errors();
        self.diags.extend(lex_diags);
        if lex_failed {
            return None;
        }

        let (program, parse_diags) = crate::parser::parse(&tokens);
        self.diags.extend(parse_diags);

        let (pub_syms, priv_syms) = collect_module_symbols(&program);
        let base_dir = canon_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));

        self.visiting.push(canon_path.to_path_buf());

        let mut import_targets = Vec::new();
        for item in &program.items {
            if let Item::Import(imp) = item {
                let target_rel = base_dir.join(&imp.path);
                let resolved = fs::canonicalize(&target_rel)
                    .ok()
                    .filter(|p| p.is_file())
                    .map(|canon| (target_rel.clone(), canon))
                    .or_else(|| {
                        crate::pkg::resolve_package_import(&imp.path, base_dir).and_then(|pkg| {
                            fs::canonicalize(&pkg).ok().map(|canon| (pkg, canon))
                        })
                    });

                let Some((resolved_path, target_canon)) = resolved else {
                    self.diags.push(Diagnostic::error(
                        "E0502",
                        "missing-module",
                        imp.span,
                        format!(
                            "imported module `{}` not found (resolved to `{}`)",
                            imp.path,
                            target_rel.display()
                        ),
                    ));
                    continue;
                };

                if self.visiting.contains(&target_canon) {
                    self.diags.push(Diagnostic::error(
                        "E0501",
                        "cyclic-import",
                        imp.span,
                        format!("cyclic import detected: `{}`", imp.path),
                    ));
                    continue;
                }

                let _ = self.load_module(&target_canon, &resolved_path);
                import_targets.push(ImportTarget {
                    alias: imp.alias.clone(),
                    canon_path: target_canon,
                    display_path: imp.path.clone(),
                });
            }
        }

        self.visiting.pop();

        let parsed = ParsedModule {
            program,
            pub_syms,
            priv_syms,
            imports: import_targets,
        };
        self.cache.insert(canon_path.to_path_buf(), parsed.clone());
        Some(parsed)
    }

    fn emit_module(
        &mut self,
        canon_path: &Path,
        module: &ParsedModule,
        alias: Option<&str>,
        is_entry: bool,
    ) {
        let emit_key = (canon_path.to_path_buf(), alias.map(|s| s.to_string()));
        if !is_entry && !self.emitted_keys.insert(emit_key) {
            return;
        }

        // First emit dependencies recursively.
        let mut aliased_imports: HashMap<String, ImportedScope> = HashMap::new();
        let mut unaliased_imports: Vec<ImportedScope> = Vec::new();

        for imp in &module.imports {
            let Some(dep_mod) = self.cache.get(&imp.canon_path).cloned() else {
                continue;
            };
            self.emit_module(&imp.canon_path, &dep_mod, imp.alias.as_deref(), false);

            let scope = ImportedScope {
                module_name: imp.display_path.clone(),
                pub_syms: dep_mod.pub_syms.clone(),
                priv_syms: dep_mod.priv_syms.clone(),
            };
            if let Some(a) = &imp.alias {
                aliased_imports.insert(a.clone(), scope);
            } else {
                unaliased_imports.push(scope);
            }
        }

        // Build rename map for items declared in this module.
        let mut rename_map: HashMap<String, String> = HashMap::new();
        if !is_entry {
            let priv_prefix = self.alloc_priv_prefix();
            if let Some(a) = alias {
                for name in &module.pub_syms {
                    rename_map.insert(name.clone(), format!("{}__{}", a, name));
                }
            }
            for name in &module.priv_syms {
                rename_map.insert(name.clone(), format!("{}{}", priv_prefix, name));
            }
        }

        let mut own_syms: HashSet<String> = HashSet::new();
        own_syms.extend(module.pub_syms.iter().cloned());
        own_syms.extend(module.priv_syms.iter().cloned());

        let include_tests = is_entry || self.emitted_tests.insert(canon_path.to_path_buf());

        let mut rewriter = ModuleRewriter {
            own_syms: &own_syms,
            rename_map: &rename_map,
            aliased_imports: &aliased_imports,
            unaliased_imports: &unaliased_imports,
            diags: &mut self.diags,
        };

        for item in &module.program.items {
            if matches!(item, Item::Import(_)) {
                continue;
            }
            if matches!(item, Item::Test(_)) && !include_tests {
                continue;
            }
            let rewritten = rewriter.rewrite_item(item.clone());
            self.merged_items.push(rewritten);
        }
    }
}

#[derive(Debug, Clone)]
struct ImportedScope {
    module_name: String,
    pub_syms: HashSet<String>,
    priv_syms: HashSet<String>,
}

fn collect_module_symbols(program: &Program) -> (HashSet<String>, HashSet<String>) {
    let mut pub_syms = HashSet::new();
    let mut priv_syms = HashSet::new();
    for item in &program.items {
        let (name, is_pub) = match item {
            Item::TypeAlias(t) => (&t.name, t.is_pub),
            Item::Struct(s) => (&s.name, s.is_pub),
            Item::Enum(e) => (&e.name, e.is_pub),
            Item::ErrorDecl(e) => (&e.name, e.is_pub),
            Item::Trait(t) => (&t.name, t.is_pub),
            Item::Fn(f) => (&f.name, f.is_pub),
            Item::ExternFn(ef) => (&ef.name, ef.is_pub),
            Item::Import(_) | Item::Impl(_) | Item::Test(_) => continue,
        };
        if is_pub {
            pub_syms.insert(name.clone());
        } else {
            priv_syms.insert(name.clone());
        }
    }
    (pub_syms, priv_syms)
}

struct ModuleRewriter<'a> {
    own_syms: &'a HashSet<String>,
    rename_map: &'a HashMap<String, String>,
    aliased_imports: &'a HashMap<String, ImportedScope>,
    unaliased_imports: &'a [ImportedScope],
    diags: &'a mut DiagnosticBag,
}

impl<'a> ModuleRewriter<'a> {
    fn resolve_symbol_name(&mut self, name: &str, span: Span, locals: &HashSet<String>) -> String {
        if locals.contains(name) {
            return name.to_string();
        }
        if let Some((alias, sym)) = name.split_once('.') {
            if let Some(scope) = self.aliased_imports.get(alias) {
                self.check_aliased_visibility(alias, sym, scope, span);
                return format!("{}__{}", alias, sym);
            }
        }
        if let Some(renamed) = self.rename_map.get(name) {
            return renamed.clone();
        }
        if !self.own_syms.contains(name) {
            self.check_unaliased_visibility(name, span);
        }
        name.to_string()
    }

    fn check_aliased_visibility(
        &mut self,
        alias: &str,
        sym: &str,
        scope: &ImportedScope,
        span: Span,
    ) {
        if !scope.pub_syms.contains(sym) && scope.priv_syms.contains(sym) {
            self.diags.push(Diagnostic::error(
                "E0503",
                "private-symbol",
                span,
                format!("symbol `{}` in module `{}` is private", sym, alias),
            ));
        }
    }

    fn check_unaliased_visibility(&mut self, name: &str, span: Span) {
        let is_pub_in_any = self
            .unaliased_imports
            .iter()
            .any(|s| s.pub_syms.contains(name));
        if is_pub_in_any {
            return;
        }
        if let Some(priv_scope) = self
            .unaliased_imports
            .iter()
            .find(|s| s.priv_syms.contains(name))
        {
            self.diags.push(Diagnostic::error(
                "E0503",
                "private-symbol",
                span,
                format!(
                    "symbol `{}` in module `{}` is private",
                    name, priv_scope.module_name
                ),
            ));
        }
    }

    fn rewrite_item(&mut self, item: Item) -> Item {
        let empty = HashSet::new();
        match item {
            Item::Import(_) => unreachable!("imports are stripped"),
            Item::TypeAlias(mut t) => {
                if let Some(renamed) = self.rename_map.get(&t.name) {
                    t.name = renamed.clone();
                }
                t.base = self.rewrite_type_expr(t.base);
                Item::TypeAlias(t)
            }
            Item::Struct(mut s) => {
                if let Some(renamed) = self.rename_map.get(&s.name) {
                    s.name = renamed.clone();
                }
                s.type_params = self.rewrite_type_params(s.type_params);
                for f in &mut s.fields {
                    f.ty = self.rewrite_type_expr(f.ty.clone());
                }
                Item::Struct(s)
            }
            Item::Enum(mut e) => {
                if let Some(renamed) = self.rename_map.get(&e.name) {
                    e.name = renamed.clone();
                }
                e.type_params = self.rewrite_type_params(e.type_params);
                for v in &mut e.variants {
                    for f in &mut v.fields {
                        f.ty = self.rewrite_type_expr(f.ty.clone());
                    }
                }
                Item::Enum(e)
            }
            Item::ErrorDecl(mut e) => {
                if let Some(renamed) = self.rename_map.get(&e.name) {
                    e.name = renamed.clone();
                }
                for v in &mut e.variants {
                    for f in &mut v.fields {
                        f.ty = self.rewrite_type_expr(f.ty.clone());
                    }
                }
                Item::ErrorDecl(e)
            }
            Item::Trait(mut t) => {
                if let Some(renamed) = self.rename_map.get(&t.name) {
                    t.name = renamed.clone();
                }
                for m in &mut t.methods {
                    for p in &mut m.params {
                        p.ty = self.rewrite_type_expr(p.ty.clone());
                    }
                    m.ret_type = m.ret_type.take().map(|ty| self.rewrite_type_expr(ty));
                    m.err_type = m.err_type.take().map(|ty| self.rewrite_type_expr(ty));
                }
                Item::Trait(t)
            }
            Item::Impl(mut imp) => {
                imp.type_params = self.rewrite_type_params(imp.type_params);
                imp.trait_name = imp
                    .trait_name
                    .map(|tn| self.resolve_symbol_name(&tn, imp.span, &empty));
                imp.target = self.rewrite_type_expr(imp.target);
                let mut methods = Vec::with_capacity(imp.methods.len());
                for m in imp.methods {
                    methods.push(self.rewrite_fn(m, true));
                }
                imp.methods = methods;
                Item::Impl(imp)
            }
            Item::Fn(f) => Item::Fn(self.rewrite_fn(f, false)),
            Item::ExternFn(mut ef) => {
                if let Some(renamed) = self.rename_map.get(&ef.name) {
                    if ef.c_name.is_none() {
                        ef.c_name = Some(ef.name.clone());
                    }
                    ef.name = renamed.clone();
                }
                for p in &mut ef.params {
                    p.ty = self.rewrite_type_expr(p.ty.clone());
                }
                ef.ret_type = ef.ret_type.take().map(|ty| self.rewrite_type_expr(ty));
                Item::ExternFn(ef)
            }
            Item::Test(mut t) => {
                let mut locals = HashSet::new();
                t.body = self.rewrite_block(t.body, &mut locals);
                Item::Test(t)
            }
        }
    }

    fn rewrite_type_params(&mut self, params: Vec<TypeParam>) -> Vec<TypeParam> {
        let empty = HashSet::new();
        params
            .into_iter()
            .map(|mut tp| {
                tp.bound = tp
                    .bound
                    .map(|b| self.resolve_symbol_name(&b, tp.span, &empty));
                tp
            })
            .collect()
    }

    fn rewrite_fn(&mut self, mut f: FnDecl, is_method: bool) -> FnDecl {
        if !is_method {
            if let Some(renamed) = self.rename_map.get(&f.name) {
                f.name = renamed.clone();
            }
        }
        f.type_params = self.rewrite_type_params(f.type_params);

        let mut locals = HashSet::new();
        if is_method {
            locals.insert("self".to_string());
        }
        for tp in &f.type_params {
            locals.insert(tp.name.clone());
        }
        for p in &mut f.params {
            p.ty = self.rewrite_type_expr(p.ty.clone());
            locals.insert(p.name.clone());
        }
        f.ret_type = f.ret_type.take().map(|ty| self.rewrite_type_expr(ty));
        f.err_type = f.err_type.take().map(|ty| self.rewrite_type_expr(ty));

        f.requires = f
            .requires
            .into_iter()
            .map(|e| self.rewrite_expr(e, &locals))
            .collect();

        let mut ensures_locals = locals.clone();
        ensures_locals.insert("result".to_string());
        f.ensures = f
            .ensures
            .into_iter()
            .map(|e| self.rewrite_expr(e, &ensures_locals))
            .collect();

        f.body = self.rewrite_block(f.body, &mut locals);
        f
    }

    fn rewrite_type_expr(&mut self, ty: TypeExpr) -> TypeExpr {
        let empty = HashSet::new();
        match ty {
            TypeExpr::Unit(span) => TypeExpr::Unit(span),
            TypeExpr::Named { name, args, span } => {
                let new_args = args
                    .into_iter()
                    .map(|a| self.rewrite_type_expr(a))
                    .collect();
                let new_name = self.resolve_symbol_name(&name, span, &empty);
                TypeExpr::Named {
                    name: new_name,
                    args: new_args,
                    span,
                }
            }
            TypeExpr::Fn { params, ret, span } => TypeExpr::Fn {
                params: params
                    .into_iter()
                    .map(|p| self.rewrite_type_expr(p))
                    .collect(),
                ret: Box::new(self.rewrite_type_expr(*ret)),
                span,
            },
            TypeExpr::Tuple { elems, span } => TypeExpr::Tuple {
                elems: elems
                    .into_iter()
                    .map(|e| self.rewrite_type_expr(e))
                    .collect(),
                span,
            },
        }
    }

    fn collect_bind_pattern_locals(pat: &BindPattern, locals: &mut HashSet<String>) {
        match pat {
            BindPattern::Wildcard(_) => {}
            BindPattern::Ident { name, .. } => {
                locals.insert(name.clone());
            }
            BindPattern::Tuple { elems, .. } => {
                for e in elems {
                    Self::collect_bind_pattern_locals(e, locals);
                }
            }
        }
    }

    fn rewrite_block(&mut self, mut block: Block, locals: &mut HashSet<String>) -> Block {
        let mut scoped_locals = locals.clone();
        let mut out_stmts = Vec::with_capacity(block.stmts.len());
        for stmt in block.stmts {
            out_stmts.push(self.rewrite_stmt(stmt, &mut scoped_locals));
        }
        block.stmts = out_stmts;
        block
    }

    fn rewrite_stmt(&mut self, stmt: Stmt, locals: &mut HashSet<String>) -> Stmt {
        match stmt {
            Stmt::Let {
                name,
                mutable,
                ty,
                value,
                span,
            } => {
                let ty = ty.map(|t| self.rewrite_type_expr(t));
                let value = self.rewrite_expr(value, locals);
                locals.insert(name.clone());
                Stmt::Let {
                    name,
                    mutable,
                    ty,
                    value,
                    span,
                }
            }
            Stmt::LetPattern {
                pattern,
                ty,
                value,
                span,
            } => {
                let ty = ty.map(|t| self.rewrite_type_expr(t));
                let value = self.rewrite_expr(value, locals);
                Self::collect_bind_pattern_locals(&pattern, locals);
                Stmt::LetPattern {
                    pattern,
                    ty,
                    value,
                    span,
                }
            }
            Stmt::Assign {
                target,
                value,
                span,
            } => Stmt::Assign {
                target: self.rewrite_expr(target, locals),
                value: self.rewrite_expr(value, locals),
                span,
            },
            Stmt::Return { value, span } => Stmt::Return {
                value: value.map(|v| self.rewrite_expr(v, locals)),
                span,
            },
            Stmt::Fail { value, span } => Stmt::Fail {
                value: self.rewrite_expr(value, locals),
                span,
            },
            Stmt::Break(s) => Stmt::Break(s),
            Stmt::Continue(s) => Stmt::Continue(s),
            Stmt::While { cond, body, span } => {
                let cond = self.rewrite_expr(cond, locals);
                let body = self.rewrite_block(body, locals);
                Stmt::While { cond, body, span }
            }
            Stmt::Loop { body, span } => {
                let body = self.rewrite_block(body, locals);
                Stmt::Loop { body, span }
            }
            Stmt::For {
                var,
                iter,
                body,
                span,
            } => {
                let iter = match iter {
                    ForIter::Range {
                        start,
                        end,
                        inclusive,
                    } => ForIter::Range {
                        start: self.rewrite_expr(start, locals),
                        end: self.rewrite_expr(end, locals),
                        inclusive,
                    },
                    ForIter::Expr(e) => ForIter::Expr(self.rewrite_expr(e, locals)),
                };
                let mut body_locals = locals.clone();
                body_locals.insert(var.clone());
                let body = self.rewrite_block(body, &mut body_locals);
                Stmt::For {
                    var,
                    iter,
                    body,
                    span,
                }
            }
            Stmt::ForPattern {
                pattern,
                iter,
                body,
                span,
            } => {
                let iter = match iter {
                    ForIter::Range {
                        start,
                        end,
                        inclusive,
                    } => ForIter::Range {
                        start: self.rewrite_expr(start, locals),
                        end: self.rewrite_expr(end, locals),
                        inclusive,
                    },
                    ForIter::Expr(e) => ForIter::Expr(self.rewrite_expr(e, locals)),
                };
                let mut body_locals = locals.clone();
                Self::collect_bind_pattern_locals(&pattern, &mut body_locals);
                let body = self.rewrite_block(body, &mut body_locals);
                Stmt::ForPattern {
                    pattern,
                    iter,
                    body,
                    span,
                }
            }
            Stmt::Expr(e) => Stmt::Expr(self.rewrite_expr(e, locals)),
        }
    }

    fn rewrite_expr(&mut self, expr: Expr, locals: &HashSet<String>) -> Expr {
        let span = expr.span;
        let kind = match expr.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit => expr.kind,
            ExprKind::FStr(parts) => ExprKind::FStr(
                parts
                    .into_iter()
                    .map(|p| match p {
                        FStrPart::Literal(s) => FStrPart::Literal(s),
                        FStrPart::Expr(e) => {
                            FStrPart::Expr(Box::new(self.rewrite_expr(*e, locals)))
                        }
                    })
                    .collect(),
            ),
            ExprKind::Ident(name) => {
                ExprKind::Ident(self.resolve_symbol_name(&name, span, locals))
            }
            ExprKind::List(elems) => ExprKind::List(
                elems
                    .into_iter()
                    .map(|e| self.rewrite_expr(e, locals))
                    .collect(),
            ),
            ExprKind::Tuple(elems) => ExprKind::Tuple(
                elems
                    .into_iter()
                    .map(|e| self.rewrite_expr(e, locals))
                    .collect(),
            ),
            ExprKind::Map(entries) => ExprKind::Map(
                entries
                    .into_iter()
                    .map(|(k, v)| (self.rewrite_expr(k, locals), self.rewrite_expr(v, locals)))
                    .collect(),
            ),
            ExprKind::Set(elems) => ExprKind::Set(
                elems
                    .into_iter()
                    .map(|e| self.rewrite_expr(e, locals))
                    .collect(),
            ),
            ExprKind::StructLit {
                name,
                type_args,
                fields,
            } => {
                let new_name = self.resolve_symbol_name(&name, span, locals);
                let new_type_args = type_args
                    .into_iter()
                    .map(|t| self.rewrite_type_expr(t))
                    .collect();
                let new_fields = fields
                    .into_iter()
                    .map(|(fnm, val)| (fnm, self.rewrite_expr(val, locals)))
                    .collect();
                ExprKind::StructLit {
                    name: new_name,
                    type_args: new_type_args,
                    fields: new_fields,
                }
            }
            ExprKind::Field { base, name } => {
                if let ExprKind::Ident(ref alias) = base.kind {
                    if !locals.contains(alias) {
                        if let Some(scope) = self.aliased_imports.get(alias).cloned() {
                            self.check_aliased_visibility(alias, &name, &scope, span);
                            return Expr {
                                kind: ExprKind::Ident(format!("{}__{}", alias, name)),
                                span,
                            };
                        }
                    }
                }
                ExprKind::Field {
                    base: Box::new(self.rewrite_expr(*base, locals)),
                    name,
                }
            }
            ExprKind::TupleIndex { base, index } => ExprKind::TupleIndex {
                base: Box::new(self.rewrite_expr(*base, locals)),
                index,
            },
            ExprKind::Index { base, index } => ExprKind::Index {
                base: Box::new(self.rewrite_expr(*base, locals)),
                index: Box::new(self.rewrite_expr(*index, locals)),
            },
            ExprKind::IndexMulti { base, indices } => ExprKind::IndexMulti {
                base: Box::new(self.rewrite_expr(*base, locals)),
                indices: indices
                    .into_iter()
                    .map(|i| self.rewrite_expr(i, locals))
                    .collect(),
            },
            ExprKind::Slice {
                base,
                start,
                end,
                step,
            } => ExprKind::Slice {
                base: Box::new(self.rewrite_expr(*base, locals)),
                start: start.map(|s| Box::new(self.rewrite_expr(*s, locals))),
                end: end.map(|e| Box::new(self.rewrite_expr(*e, locals))),
                step: step.map(|st| Box::new(self.rewrite_expr(*st, locals))),
            },
            ExprKind::Call {
                callee,
                type_args,
                args,
            } => ExprKind::Call {
                callee: Box::new(self.rewrite_expr(*callee, locals)),
                type_args: type_args
                    .into_iter()
                    .map(|t| self.rewrite_type_expr(t))
                    .collect(),
                args: args
                    .into_iter()
                    .map(|a| self.rewrite_expr(a, locals))
                    .collect(),
            },
            ExprKind::Unary { op, expr } => ExprKind::Unary {
                op,
                expr: Box::new(self.rewrite_expr(*expr, locals)),
            },
            ExprKind::Binary { op, left, right } => ExprKind::Binary {
                op,
                left: Box::new(self.rewrite_expr(*left, locals)),
                right: Box::new(self.rewrite_expr(*right, locals)),
            },
            ExprKind::Try(e) => ExprKind::Try(Box::new(self.rewrite_expr(*e, locals))),
            ExprKind::Catch {
                expr,
                err_var,
                handler,
            } => {
                let expr = Box::new(self.rewrite_expr(*expr, locals));
                let mut handler_locals = locals.clone();
                handler_locals.insert(err_var.clone());
                let handler = self.rewrite_block(handler, &mut handler_locals);
                ExprKind::Catch {
                    expr,
                    err_var,
                    handler,
                }
            }
            ExprKind::NullCoalesce { expr, fallback } => ExprKind::NullCoalesce {
                expr: Box::new(self.rewrite_expr(*expr, locals)),
                fallback: Box::new(self.rewrite_expr(*fallback, locals)),
            },
            ExprKind::If {
                cond,
                then_block,
                else_block,
            } => {
                let cond = Box::new(self.rewrite_expr(*cond, locals));
                let mut then_locals = locals.clone();
                let then_block = self.rewrite_block(then_block, &mut then_locals);
                let else_block = else_block.map(|eb| {
                    let mut else_locals = locals.clone();
                    self.rewrite_block(eb, &mut else_locals)
                });
                ExprKind::If {
                    cond,
                    then_block,
                    else_block,
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let scrutinee = Box::new(self.rewrite_expr(*scrutinee, locals));
                let mut new_arms = Vec::with_capacity(arms.len());
                for mut arm in arms {
                    let mut arm_locals = locals.clone();
                    arm.pattern = self.rewrite_pattern(arm.pattern, &mut arm_locals);
                    arm.body = self.rewrite_expr(arm.body, &arm_locals);
                    new_arms.push(arm);
                }
                ExprKind::Match {
                    scrutinee,
                    arms: new_arms,
                }
            }
            ExprKind::With { overrides, body } => {
                let overrides = overrides
                    .into_iter()
                    .map(|mut ov| {
                        ov.args = ov
                            .args
                            .into_iter()
                            .map(|a| self.rewrite_expr(a, locals))
                            .collect();
                        ov
                    })
                    .collect();
                let mut body_locals = locals.clone();
                let body = self.rewrite_block(body, &mut body_locals);
                ExprKind::With { overrides, body }
            }
            ExprKind::Scope { body } => {
                let mut body_locals = locals.clone();
                ExprKind::Scope {
                    body: self.rewrite_block(body, &mut body_locals),
                }
            }
            ExprKind::Spawn { expr } => ExprKind::Spawn {
                expr: Box::new(self.rewrite_expr(*expr, locals)),
            },
            ExprKind::Closure {
                params,
                ret_type,
                body,
            } => {
                let mut closure_locals = locals.clone();
                let new_params = params
                    .into_iter()
                    .map(|mut p| {
                        p.ty = p.ty.map(|t| self.rewrite_type_expr(t));
                        closure_locals.insert(p.name.clone());
                        p
                    })
                    .collect();
                let new_ret_type = ret_type.map(|t| self.rewrite_type_expr(t));
                let new_body = Box::new(self.rewrite_expr(*body, &closure_locals));
                ExprKind::Closure {
                    params: new_params,
                    ret_type: new_ret_type,
                    body: new_body,
                }
            }
            ExprKind::Block(b) => {
                let mut body_locals = locals.clone();
                ExprKind::Block(self.rewrite_block(b, &mut body_locals))
            }
        };
        Expr { kind, span }
    }

    fn rewrite_pattern(&mut self, pat: Pattern, arm_locals: &mut HashSet<String>) -> Pattern {
        let empty = HashSet::new();
        match pat {
            Pattern::Wildcard(_) | Pattern::Int(_, _) | Pattern::Bool(_, _) | Pattern::Str(_, _) => {
                pat
            }
            Pattern::Ident(name, span) => {
                arm_locals.insert(name.clone());
                Pattern::Ident(name, span)
            }
            Pattern::Variant {
                enum_name,
                variant_name,
                bindings,
                span,
            } => {
                let enum_name = enum_name.map(|en| self.resolve_symbol_name(&en, span, &empty));
                let bindings = bindings
                    .into_iter()
                    .map(|b| self.rewrite_pattern(b, arm_locals))
                    .collect();
                Pattern::Variant {
                    enum_name,
                    variant_name,
                    bindings,
                    span,
                }
            }
            Pattern::Tuple(elems, span) => Pattern::Tuple(
                elems
                    .into_iter()
                    .map(|e| self.rewrite_pattern(e, arm_locals))
                    .collect(),
                span,
            ),
        }
    }
}

/// Load `entry_file`, recursively resolve all `import` declarations, check for
/// missing modules (`E0502`), cyclic imports (`E0501`), and `pub` visibility
/// (`E0503`), and merge everything into a single `Program` with `Item::Import`
/// stripped.
pub fn load_program(entry_file: &Path) -> (Program, DiagnosticBag) {
    let mut loader = ModuleLoader::new();
    loader.load_entry(entry_file);
    (
        Program {
            items: loader.merged_items,
        },
        loader.diags,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::{SystemTime, UNIX_EPOCH};

    static TEST_COUNTER: AtomicUsize = AtomicUsize::new(0);

    fn temp_dir(label: &str) -> PathBuf {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = std::env::temp_dir().join(format!("monster_mod_test_{}_{}_{}", label, id, stamp));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn load_manifest_parses_fields_and_comments() {
        let dir = temp_dir("manifest_ok");
        fs::write(
            dir.join("monster.toml"),
            r#"# project manifest
[package]
name = "demo_app" # app name
version = '0.2.0'
entry = "src/main.mon"
"#,
        )
        .unwrap();

        let m = load_manifest(&dir).expect("should parse manifest");
        assert_eq!(m.name, "demo_app");
        assert_eq!(m.version, "0.2.0");
        assert_eq!(m.entry, "src/main.mon");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_manifest_missing_entry_errors() {
        let dir = temp_dir("manifest_missing_entry");
        fs::write(dir.join("monster.toml"), "name = \"x\"\nversion = \"0.1.0\"\n").unwrap();

        let err = load_manifest(&dir).unwrap_err();
        assert!(err.contains("entry"), "unexpected err: {}", err);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_program_missing_import_emits_e0502() {
        let dir = temp_dir("missing_import");
        let main_path = dir.join("main.mon");
        fs::write(
            &main_path,
            "import \"does_not_exist.mon\"\nfn main() -> Int { 0 }\n",
        )
        .unwrap();

        let (_prog, diags) = load_program(&main_path);
        assert!(diags.has_errors());
        assert!(diags.items.iter().any(|d| d.code == "E0502"));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_program_cyclic_import_emits_e0501() {
        let dir = temp_dir("cycle");
        let a_path = dir.join("a.mon");
        let b_path = dir.join("b.mon");
        fs::write(&a_path, "import \"b.mon\"\npub fn fa() -> Int { 1 }\n").unwrap();
        fs::write(&b_path, "import \"a.mon\"\npub fn fb() -> Int { 2 }\n").unwrap();

        let (_prog, diags) = load_program(&a_path);
        assert!(diags.has_errors());
        assert!(diags.items.iter().any(|d| d.code == "E0501"));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_program_aliased_import_rewrites_and_checks_visibility() {
        let dir = temp_dir("aliased");
        let math_path = dir.join("math.mon");
        let main_path = dir.join("main.mon");
        fs::write(
            &math_path,
            r#"fn hidden(x: Int) -> Int { x + 1 }
pub fn add_one(x: Int) -> Int { hidden(x) }
"#,
        )
        .unwrap();
        fs::write(
            &main_path,
            r#"import "math.mon" as m
fn main() -> Int {
    m.add_one(41)
}
"#,
        )
        .unwrap();

        let (prog, diags) = load_program(&main_path);
        assert!(!diags.has_errors(), "unexpected diags: {:?}", diags.items);
        assert!(!prog.items.iter().any(|i| matches!(i, Item::Import(_))));
        assert!(prog
            .items
            .iter()
            .any(|i| matches!(i, Item::Fn(f) if f.name == "m__add_one")));

        // Check main's call was rewritten to m__add_one
        let main_fn = prog
            .items
            .iter()
            .find_map(|i| match i {
                Item::Fn(f) if f.name == "main" => Some(f),
                _ => None,
            })
            .expect("main fn");
        let Stmt::Expr(Expr {
            kind: ExprKind::Call { callee, .. },
            ..
        }) = &main_fn.body.stmts[0]
        else {
            panic!("expected call expr");
        };
        assert!(matches!(&callee.kind, ExprKind::Ident(s) if s == "m__add_one"));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_program_aliased_private_access_emits_e0503() {
        let dir = temp_dir("aliased_priv");
        let math_path = dir.join("math.mon");
        let main_path = dir.join("main.mon");
        fs::write(&math_path, "fn secret() -> Int { 7 }\n").unwrap();
        fs::write(
            &main_path,
            "import \"math.mon\" as m\nfn main() -> Int { m.secret() }\n",
        )
        .unwrap();

        let (_prog, diags) = load_program(&main_path);
        assert!(diags.has_errors());
        assert!(diags.items.iter().any(|d| d.code == "E0503"));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_program_unaliased_import_enforces_visibility() {
        let dir = temp_dir("unaliased_priv");
        let util_path = dir.join("util.mon");
        let main_path = dir.join("main.mon");
        fs::write(
            &util_path,
            "fn priv_helper() -> Int { 9 }\npub fn pub_helper() -> Int { priv_helper() }\n",
        )
        .unwrap();
        fs::write(
            &main_path,
            "import \"util.mon\"\nfn main() -> Int { priv_helper() }\n",
        )
        .unwrap();

        let (_prog, diags) = load_program(&main_path);
        assert!(diags.has_errors());
        assert!(diags.items.iter().any(|d| d.code == "E0503"));

        // Now test valid unaliased pub call
        fs::write(
            &main_path,
            "import \"util.mon\"\nfn main() -> Int { pub_helper() }\n",
        )
        .unwrap();
        let (prog2, diags2) = load_program(&main_path);
        assert!(!diags2.has_errors(), "unexpected diags: {:?}", diags2.items);
        assert!(prog2
            .items
            .iter()
            .any(|i| matches!(i, Item::Fn(f) if f.name == "pub_helper")));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_program_diamond_import_deduplicates() {
        let dir = temp_dir("diamond");
        fs::write(dir.join("shared.mon"), "pub fn base() -> Int { 5 }\n").unwrap();
        fs::write(
            dir.join("left.mon"),
            "import \"shared.mon\"\npub fn l() -> Int { base() + 1 }\n",
        )
        .unwrap();
        fs::write(
            dir.join("right.mon"),
            "import \"shared.mon\"\npub fn r() -> Int { base() + 2 }\n",
        )
        .unwrap();
        let main_path = dir.join("main.mon");
        fs::write(
            &main_path,
            "import \"left.mon\"\nimport \"right.mon\"\nfn main() -> Int { l() + r() }\n",
        )
        .unwrap();

        let (prog, diags) = load_program(&main_path);
        assert!(!diags.has_errors(), "unexpected diags: {:?}", diags.items);
        let base_count = prog
            .items
            .iter()
            .filter(|i| matches!(i, Item::Fn(f) if f.name == "base"))
            .count();
        assert_eq!(base_count, 1);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_program_nested_subdirs_and_impl_enum_rewriting() {
        let dir = temp_dir("nested_subdirs");
        fs::create_dir_all(dir.join("pkg")).unwrap();
        fs::write(
            dir.join("pkg/types.mon"),
            r#"pub enum Status {
    Ok
    Fail(code: Int)
}
pub struct Counter {
    val: Int
}
impl Counter {
    pub fn inc(self) -> Int {
        self.val + 1
    }
}
"#,
        )
        .unwrap();
        fs::write(
            dir.join("pkg/api.mon"),
            r#"import "types.mon"
pub fn check_status(s: Int) -> Int {
    let c = Counter { val: s }
    c.inc()
}
"#,
        )
        .unwrap();
        let main_path = dir.join("main.mon");
        fs::write(
            &main_path,
            r#"import "pkg/types.mon" as ty
import "pkg/api.mon" as api
fn main() -> Int {
    api.check_status(1)
}
"#,
        )
        .unwrap();

        let (prog, diags) = load_program(&main_path);
        assert!(!diags.has_errors(), "unexpected diags: {:?}", diags.items);
        assert!(prog
            .items
            .iter()
            .any(|i| matches!(i, Item::Enum(e) if e.name == "ty__Status")));
        assert!(prog
            .items
            .iter()
            .any(|i| matches!(i, Item::Struct(s) if s.name == "ty__Counter")));
        assert!(prog
            .items
            .iter()
            .any(|i| matches!(i, Item::Fn(f) if f.name == "api__check_status")));
        assert!(prog.items.iter().any(|i| matches!(
            i,
            Item::Impl(imp) if matches!(&imp.target, TypeExpr::Named { name, .. } if name == "ty__Counter")
        )));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_program_local_shadow_does_not_false_trigger_e0503() {
        let dir = temp_dir("local_shadow");
        fs::write(dir.join("helper.mon"), "fn secret() -> Int { 1 }\n").unwrap();
        let main_path = dir.join("main.mon");
        fs::write(
            &main_path,
            r#"import "helper.mon"
fn use_local(secret: Int) -> Int {
    secret + 1
}
"#,
        )
        .unwrap();

        let (_prog, diags) = load_program(&main_path);
        assert!(!diags.has_errors(), "unexpected diags: {:?}", diags.items);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_program_resolves_package_imports_from_monster_deps() {
        let dir = temp_dir("pkg_import");
        let dep_dir = dir.join(".monster/deps/jsonx");
        fs::create_dir_all(dep_dir.join("src")).unwrap();
        fs::write(dep_dir.join("src/lib.mon"), "pub fn parse_ok() -> Int { 42 }\n").unwrap();
        fs::write(dep_dir.join("sub.mon"), "pub fn sub_fn() -> Int { 8 }\n").unwrap();

        fs::create_dir_all(dir.join("src")).unwrap();
        let main_path = dir.join("src/main.mon");
        fs::write(
            &main_path,
            r#"import "jsonx" as jx
import "jsonx/sub.mon"
fn main() -> Int {
    jx.parse_ok() + sub_fn()
}
"#,
        )
        .unwrap();

        let (prog, diags) = load_program(&main_path);
        assert!(!diags.has_errors(), "unexpected diags: {:?}", diags.items);
        assert!(prog
            .items
            .iter()
            .any(|i| matches!(i, Item::Fn(f) if f.name == "jx__parse_ok")));
        assert!(prog
            .items
            .iter()
            .any(|i| matches!(i, Item::Fn(f) if f.name == "sub_fn")));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn rewriter_handles_extern_fn_type_expr_fn_and_closure() {
        let sp = Span::default();
        let own_syms: HashSet<String> = ["c_atoi", "helper"].into_iter().map(String::from).collect();
        let rename_map: HashMap<String, String> = [("c_atoi".to_string(), "c__c_atoi".to_string())]
            .into_iter()
            .collect();
        let mut aliased_imports = HashMap::new();
        aliased_imports.insert(
            "m".to_string(),
            ImportedScope {
                module_name: "mod.mon".to_string(),
                pub_syms: ["MyType", "pub_fn"].into_iter().map(String::from).collect(),
                priv_syms: ["secret_fn"].into_iter().map(String::from).collect(),
            },
        );
        let unaliased_imports = Vec::new();
        let mut diags = DiagnosticBag::new();

        let mut rewriter = ModuleRewriter {
            own_syms: &own_syms,
            rename_map: &rename_map,
            aliased_imports: &aliased_imports,
            unaliased_imports: &unaliased_imports,
            diags: &mut diags,
        };

        // 1. ExternFn renaming preserves c_name and rewrites param/ret TypeExpr::Fn
        let ext = Item::ExternFn(ExternFnDecl {
            is_pub: true,
            name: "c_atoi".to_string(),
            c_name: None,
            params: vec![Param {
                name: "cb".to_string(),
                is_mut: false,
                ty: TypeExpr::Fn {
                    params: vec![TypeExpr::Named {
                        name: "m.MyType".to_string(),
                        args: vec![],
                        span: sp,
                    }],
                    ret: Box::new(TypeExpr::Unit(sp)),
                    span: sp,
                },
                span: sp,
            }],
            ret_type: Some(TypeExpr::Named {
                name: "m.MyType".to_string(),
                args: vec![],
                span: sp,
            }),
            span: sp,
        });
        let rewritten_ext = rewriter.rewrite_item(ext);
        let Item::ExternFn(ef) = rewritten_ext else {
            panic!("expected ExternFn");
        };
        assert_eq!(ef.name, "c__c_atoi");
        assert_eq!(ef.c_name.as_deref(), Some("c_atoi"));
        assert!(matches!(
            &ef.params[0].ty,
            TypeExpr::Fn { params, .. }
                if matches!(&params[0], TypeExpr::Named { name, .. } if name == "m__MyType")
        ));
        assert!(matches!(
            &ef.ret_type,
            Some(TypeExpr::Named { name, .. }) if name == "m__MyType"
        ));

        // 2. Closure rewriting rewrites param/ret types and body references while respecting param locals
        let closure_expr = Expr {
            kind: ExprKind::Closure {
                params: vec![
                    ClosureParam {
                        name: "x".to_string(),
                        ty: Some(TypeExpr::Named {
                            name: "m.MyType".to_string(),
                            args: vec![],
                            span: sp,
                        }),
                        span: sp,
                    },
                    ClosureParam {
                        name: "pub_fn".to_string(), // shadows name locally
                        ty: None,
                        span: sp,
                    },
                ],
                ret_type: Some(TypeExpr::Fn {
                    params: vec![],
                    ret: Box::new(TypeExpr::Named {
                        name: "m.MyType".to_string(),
                        args: vec![],
                        span: sp,
                    }),
                    span: sp,
                }),
                body: Box::new(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Field {
                                base: Box::new(Expr {
                                    kind: ExprKind::Ident("m".to_string()),
                                    span: sp,
                                }),
                                name: "pub_fn".to_string(),
                            },
                            span: sp,
                        }),
                        type_args: vec![],
                        args: vec![Expr {
                            kind: ExprKind::Ident("pub_fn".to_string()),
                            span: sp,
                        }],
                    },
                    span: sp,
                }),
            },
            span: sp,
        };
        let locals = HashSet::new();
        let rewritten_cl = rewriter.rewrite_expr(closure_expr, &locals);
        let ExprKind::Closure {
            params,
            ret_type,
            body,
        } = rewritten_cl.kind
        else {
            panic!("expected Closure");
        };
        assert!(matches!(
            &params[0].ty,
            Some(TypeExpr::Named { name, .. }) if name == "m__MyType"
        ));
        assert!(matches!(
            &ret_type,
            Some(TypeExpr::Fn { ret, .. })
                if matches!(ret.as_ref(), TypeExpr::Named { name, .. } if name == "m__MyType")
        ));
        let ExprKind::Call { callee, args, .. } = body.kind else {
            panic!("expected Call in closure body");
        };
        assert!(matches!(&callee.kind, ExprKind::Ident(s) if s == "m__pub_fn"));
        assert!(matches!(&args[0].kind, ExprKind::Ident(s) if s == "pub_fn"));
        assert!(!diags.has_errors());
    }

    #[test]
    fn load_program_assigns_distinct_file_ids_to_modules() {
        let dir = temp_dir("distinct_file_ids");
        fs::write(dir.join("helper.mon"), "pub fn helper_fn() -> Int { 7 }\n").unwrap();
        let main_path = dir.join("main.mon");
        fs::write(
            &main_path,
            "import \"helper.mon\"\nfn main() -> Int { helper_fn() }\n",
        )
        .unwrap();

        let (prog, diags) = load_program(&main_path);
        assert!(!diags.has_errors(), "unexpected diags: {:?}", diags.items);

        let helper_span = prog
            .items
            .iter()
            .find_map(|i| match i {
                Item::Fn(f) if f.name == "helper_fn" => Some(f.span),
                _ => None,
            })
            .expect("missing helper_fn");
        let main_span = prog
            .items
            .iter()
            .find_map(|i| match i {
                Item::Fn(f) if f.name == "main" => Some(f.span),
                _ => None,
            })
            .expect("missing main");

        assert_ne!(
            helper_span.file_id, main_span.file_id,
            "expected distinct file_id per module file"
        );
        assert_eq!(main_span.file_id, 0);
        assert_eq!(helper_span.file_id, 1);

        let _ = fs::remove_dir_all(&dir);
    }
}
