use std::fmt::Write;

use crate::ast::*;
use crate::diag::DiagnosticBag;

const INDENT: &str = "    ";

const PREC_LOWEST: u8 = 0;
const PREC_CATCH: u8 = 1;
const PREC_COALESCE: u8 = 2;
const PREC_OR: u8 = 3;
const PREC_AND: u8 = 4;
const PREC_CMP: u8 = 5;
const PREC_BIT_OR: u8 = 6;
const PREC_BIT_XOR: u8 = 7;
const PREC_BIT_AND: u8 = 8;
const PREC_SHIFT: u8 = 9;
const PREC_ADD: u8 = 10;
const PREC_MUL: u8 = 11;
const PREC_UNARY: u8 = 12;
const PREC_POSTFIX: u8 = 13;
const PREC_ATOM: u8 = 14;

/// Format a parsed Monster `Program` into canonical Monster source code.
pub fn format_program(program: &Program) -> String {
    let mut out = String::new();
    for (i, item) in program.items.iter().enumerate() {
        if i > 0 {
            out.push_str("\n\n");
        }
        fmt_item(item, &mut out);
    }
    if !program.items.is_empty() {
        out.push('\n');
    }
    out
}

/// Lex, parse, and format Monster source code into canonical style.
pub fn format_source(src: &str) -> Result<String, DiagnosticBag> {
    let (tokens, lex_diags) = crate::lexer::tokenize(src);
    if lex_diags.has_errors() {
        return Err(lex_diags);
    }
    let (program, parse_diags) = crate::parser::parse(&tokens);
    if parse_diags.has_errors() {
        return Err(parse_diags);
    }
    Ok(format_program(&program))
}

fn push_indent(out: &mut String, level: usize) {
    for _ in 0..level {
        out.push_str(INDENT);
    }
}

fn fmt_item(item: &Item, out: &mut String) {
    match item {
        Item::Import(imp) => fmt_import(imp, out),
        Item::TypeAlias(t) => fmt_type_alias(t, out),
        Item::Struct(s) => fmt_struct(s, out),
        Item::Enum(e) => fmt_enum(e, out),
        Item::ErrorDecl(e) => fmt_error_decl(e, out),
        Item::Trait(t) => fmt_trait(t, out),
        Item::Impl(imp) => fmt_impl(imp, out),
        Item::Fn(f) => fmt_fn_with_indent(f, 0, out),
        Item::ExternFn(ef) => fmt_extern_fn(ef, out),
        Item::Test(t) => fmt_test(t, out),
    }
}

fn fmt_import(imp: &ImportDecl, out: &mut String) {
    out.push_str("import ");
    fmt_string_lit(&imp.path, out);
    if let Some(alias) = &imp.alias {
        out.push_str(" as ");
        out.push_str(alias);
    }
}

fn fmt_type_params(params: &[TypeParam], out: &mut String) {
    if params.is_empty() {
        return;
    }
    out.push('[');
    for (i, tp) in params.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&tp.name);
        if let Some(bound) = &tp.bound {
            out.push_str(": ");
            out.push_str(bound);
        }
    }
    out.push(']');
}

fn fmt_type_args(args: &[TypeExpr], out: &mut String) {
    if args.is_empty() {
        return;
    }
    out.push('[');
    for (i, arg) in args.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        fmt_type_expr(arg, out);
    }
    out.push(']');
}

fn fmt_type_alias(t: &TypeAliasDecl, out: &mut String) {
    if t.is_pub {
        out.push_str("pub ");
    }
    out.push_str("type ");
    out.push_str(&t.name);
    out.push_str(" = ");
    if t.distinct {
        out.push_str("distinct ");
    }
    fmt_type_expr(&t.base, out);
    if let Some(ref r) = t.refinement {
        out.push_str(" where ");
        fmt_refinement(r, out);
    }
}

fn fmt_refinement(r: &Refinement, out: &mut String) {
    match r {
        Refinement::Range {
            min,
            max,
            inclusive,
            ..
        } => {
            let op = if *inclusive { "..=" } else { ".." };
            let _ = write!(out, "{}{}{}", min, op, max);
        }
        Refinement::Predicate {
            target, op, value, ..
        } => {
            let target_str = match target {
                RefineTarget::It => "it",
                RefineTarget::Len => "len",
            };
            let _ = write!(out, "{} {} {}", target_str, bin_op_str(*op), value);
        }
    }
}

fn fmt_struct(s: &StructDecl, out: &mut String) {
    if s.is_pub {
        out.push_str("pub ");
    }
    out.push_str("struct ");
    out.push_str(&s.name);
    fmt_type_params(&s.type_params, out);
    out.push_str(" {");
    if s.fields.is_empty() {
        out.push('}');
        return;
    }
    out.push('\n');
    for field in &s.fields {
        push_indent(out, 1);
        out.push_str(&field.name);
        out.push_str(": ");
        fmt_type_expr(&field.ty, out);
        out.push('\n');
    }
    out.push('}');
}

fn fmt_enum(e: &EnumDecl, out: &mut String) {
    fmt_variants(e.is_pub, "enum", &e.name, &e.type_params, &e.variants, out);
}

fn fmt_error_decl(e: &ErrorDecl, out: &mut String) {
    fmt_variants(e.is_pub, "error", &e.name, &[], &e.variants, out);
}

fn fmt_variants(
    is_pub: bool,
    kw: &str,
    name: &str,
    type_params: &[TypeParam],
    variants: &[Variant],
    out: &mut String,
) {
    if is_pub {
        out.push_str("pub ");
    }
    let _ = write!(out, "{} {}", kw, name);
    fmt_type_params(type_params, out);
    out.push_str(" {");
    if variants.is_empty() {
        out.push('}');
        return;
    }
    out.push('\n');
    for v in variants {
        push_indent(out, 1);
        out.push_str(&v.name);
        if !v.fields.is_empty() {
            out.push('(');
            let all_positional = v
                .fields
                .iter()
                .enumerate()
                .all(|(idx, f)| f.name == format!("_{}", idx));
            for (idx, f) in v.fields.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                if !all_positional {
                    out.push_str(&f.name);
                    out.push_str(": ");
                }
                fmt_type_expr(&f.ty, out);
            }
            out.push(')');
        }
        out.push('\n');
    }
    out.push('}');
}

fn fmt_trait(t: &TraitDecl, out: &mut String) {
    if t.is_pub {
        out.push_str("pub ");
    }
    let _ = write!(out, "trait {} {{", t.name);
    if t.methods.is_empty() {
        out.push('}');
        return;
    }
    out.push('\n');
    for m in &t.methods {
        push_indent(out, 1);
        let _ = write!(out, "fn {}(", m.name);
        fmt_params(&m.params, out);
        out.push(')');
        fmt_sig_tail(&m.ret_type, &m.err_type, &m.uses, out);
        out.push('\n');
    }
    out.push('}');
}

fn fmt_impl(imp: &ImplDecl, out: &mut String) {
    out.push_str("impl");
    fmt_type_params(&imp.type_params, out);
    out.push(' ');
    if let Some(trait_name) = &imp.trait_name {
        out.push_str(trait_name);
        out.push_str(" for ");
    }
    fmt_type_expr(&imp.target, out);
    out.push_str(" {");
    if imp.methods.is_empty() {
        out.push('}');
        return;
    }
    out.push('\n');
    for (i, m) in imp.methods.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        push_indent(out, 1);
        fmt_fn_with_indent(m, 1, out);
        out.push('\n');
    }
    out.push('}');
}

fn fmt_params(params: &[Param], out: &mut String) {
    for (i, p) in params.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        if p.name == "self"
            && matches!(&p.ty, TypeExpr::Named { name, args, .. } if name == "Self" && args.is_empty())
        {
            if p.is_mut {
                out.push_str("mut self");
            } else {
                out.push_str("self");
            }
        } else {
            if p.is_mut {
                out.push_str("mut ");
            }
            out.push_str(&p.name);
            out.push_str(": ");
            fmt_type_expr(&p.ty, out);
        }
    }
}

fn fmt_sig_tail(
    ret_type: &Option<TypeExpr>,
    err_type: &Option<TypeExpr>,
    uses: &[String],
    out: &mut String,
) {
    if let Some(ret) = ret_type {
        out.push_str(" -> ");
        fmt_type_expr(ret, out);
    }
    if let Some(err) = err_type {
        out.push_str(" ! ");
        fmt_type_expr(err, out);
    }
    if !uses.is_empty() {
        out.push_str(" uses (");
        for (i, cap) in uses.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            out.push_str(cap);
        }
        out.push(')');
    }
}

fn fmt_fn_with_indent(f: &FnDecl, indent: usize, out: &mut String) {
    if f.is_pub {
        out.push_str("pub ");
    }
    out.push_str("fn ");
    out.push_str(&f.name);
    fmt_type_params(&f.type_params, out);
    out.push('(');
    fmt_params(&f.params, out);
    out.push(')');

    fmt_sig_tail(&f.ret_type, &f.err_type, &f.uses, out);

    if !f.requires.is_empty() || !f.ensures.is_empty() {
        out.push('\n');
        for req in &f.requires {
            push_indent(out, indent + 1);
            out.push_str("requires ");
            fmt_expr(req, PREC_LOWEST, indent + 1, true, out);
            out.push('\n');
        }
        for ens in &f.ensures {
            push_indent(out, indent + 1);
            out.push_str("ensures ");
            fmt_expr(ens, PREC_LOWEST, indent + 1, true, out);
            out.push('\n');
        }
        push_indent(out, indent);
    } else {
        out.push(' ');
    }

    fmt_block(&f.body, indent, out);
}

fn fmt_extern_fn(ef: &ExternFnDecl, out: &mut String) {
    if ef.is_pub {
        out.push_str("pub ");
    }
    out.push_str("extern ");
    if let Some(c_name) = &ef.c_name {
        fmt_string_lit(c_name, out);
        out.push(' ');
    }
    out.push_str("fn ");
    out.push_str(&ef.name);
    out.push('(');
    fmt_params(&ef.params, out);
    out.push(')');
    if let Some(ret) = &ef.ret_type {
        out.push_str(" -> ");
        fmt_type_expr(ret, out);
    }
}

fn fmt_test(t: &TestDecl, out: &mut String) {
    out.push_str("test ");
    fmt_string_lit(&t.name, out);
    out.push(' ');
    fmt_block(&t.body, 0, out);
}

fn fmt_type_expr(ty: &TypeExpr, out: &mut String) {
    match ty {
        TypeExpr::Unit(_) => out.push_str("Unit"),
        TypeExpr::Named { name, args, .. } => {
            out.push_str(name);
            fmt_type_args(args, out);
        }
        TypeExpr::Fn { params, ret, .. } => {
            out.push_str("fn(");
            for (i, p) in params.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                fmt_type_expr(p, out);
            }
            out.push_str(") -> ");
            fmt_type_expr(ret, out);
        }
        TypeExpr::Tuple { elems, .. } => {
            out.push('(');
            for (i, e) in elems.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                fmt_type_expr(e, out);
            }
            out.push(')');
        }
    }
}

fn fmt_bind_pattern(pat: &BindPattern, out: &mut String) {
    match pat {
        BindPattern::Wildcard(_) => out.push('_'),
        BindPattern::Ident { name, mutable, .. } => {
            if *mutable {
                out.push_str("mut ");
            }
            out.push_str(name);
        }
        BindPattern::Tuple { elems, .. } => {
            out.push('(');
            for (i, e) in elems.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                fmt_bind_pattern(e, out);
            }
            out.push(')');
        }
    }
}

fn fmt_block(block: &Block, indent: usize, out: &mut String) {
    if block.stmts.is_empty() {
        out.push_str("{}");
        return;
    }
    out.push_str("{\n");
    for stmt in &block.stmts {
        push_indent(out, indent + 1);
        fmt_stmt(stmt, indent + 1, out);
        out.push('\n');
    }
    push_indent(out, indent);
    out.push('}');
}

fn fmt_stmt(stmt: &Stmt, indent: usize, out: &mut String) {
    match stmt {
        Stmt::Let {
            name,
            mutable,
            ty,
            value,
            ..
        } => {
            out.push_str("let ");
            if *mutable {
                out.push_str("mut ");
            }
            out.push_str(name);
            if let Some(t) = ty {
                out.push_str(": ");
                fmt_type_expr(t, out);
            }
            out.push_str(" = ");
            fmt_expr(value, PREC_LOWEST, indent, false, out);
        }
        Stmt::LetPattern {
            pattern, ty, value, ..
        } => {
            out.push_str("let ");
            fmt_bind_pattern(pattern, out);
            if let Some(t) = ty {
                out.push_str(": ");
                fmt_type_expr(t, out);
            }
            out.push_str(" = ");
            fmt_expr(value, PREC_LOWEST, indent, false, out);
        }
        Stmt::Assign { target, value, .. } => {
            fmt_expr(target, PREC_LOWEST, indent, false, out);
            out.push_str(" = ");
            fmt_expr(value, PREC_LOWEST, indent, false, out);
        }
        Stmt::Return { value, .. } => {
            out.push_str("return");
            if let Some(v) = value {
                out.push(' ');
                fmt_expr(v, PREC_LOWEST, indent, false, out);
            }
        }
        Stmt::Fail { value, .. } => {
            out.push_str("fail ");
            fmt_expr(value, PREC_LOWEST, indent, false, out);
        }
        Stmt::Break(_) => out.push_str("break"),
        Stmt::Continue(_) => out.push_str("continue"),
        Stmt::While { cond, body, .. } => {
            out.push_str("while ");
            fmt_expr(cond, PREC_LOWEST, indent, true, out);
            out.push(' ');
            fmt_block(body, indent, out);
        }
        Stmt::Loop { body, .. } => {
            out.push_str("loop ");
            fmt_block(body, indent, out);
        }
        Stmt::For {
            var, iter, body, ..
        } => {
            let _ = write!(out, "for {} in ", var);
            match iter {
                ForIter::Range {
                    start,
                    end,
                    inclusive,
                } => {
                    fmt_expr(start, PREC_LOWEST, indent, true, out);
                    out.push_str(if *inclusive { "..=" } else { ".." });
                    fmt_expr(end, PREC_LOWEST, indent, true, out);
                }
                ForIter::Expr(e) => {
                    fmt_expr(e, PREC_LOWEST, indent, true, out);
                }
            }
            out.push(' ');
            fmt_block(body, indent, out);
        }
        Stmt::ForPattern {
            pattern,
            iter,
            body,
            ..
        } => {
            out.push_str("for ");
            fmt_bind_pattern(pattern, out);
            out.push_str(" in ");
            match iter {
                ForIter::Range {
                    start,
                    end,
                    inclusive,
                } => {
                    fmt_expr(start, PREC_LOWEST, indent, true, out);
                    out.push_str(if *inclusive { "..=" } else { ".." });
                    fmt_expr(end, PREC_LOWEST, indent, true, out);
                }
                ForIter::Expr(e) => {
                    fmt_expr(e, PREC_LOWEST, indent, true, out);
                }
            }
            out.push(' ');
            fmt_block(body, indent, out);
        }
        Stmt::Expr(e) => {
            fmt_expr(e, PREC_LOWEST, indent, false, out);
        }
    }
}

fn expr_prec(kind: &ExprKind) -> u8 {
    match kind {
        ExprKind::With { .. }
        | ExprKind::Scope { .. }
        | ExprKind::Spawn { .. }
        | ExprKind::If { .. }
        | ExprKind::Match { .. }
        | ExprKind::Closure { .. }
        | ExprKind::Block(_) => PREC_LOWEST,
        ExprKind::Catch { .. } => PREC_CATCH,
        ExprKind::NullCoalesce { .. } => PREC_COALESCE,
        ExprKind::Binary { op, .. } => match op {
            BinOp::Or => PREC_OR,
            BinOp::And => PREC_AND,
            BinOp::Eq
            | BinOp::Neq
            | BinOp::Lt
            | BinOp::Lte
            | BinOp::Gt
            | BinOp::Gte
            | BinOp::In
            | BinOp::NotIn => PREC_CMP,
            BinOp::BitOr => PREC_BIT_OR,
            BinOp::BitXor => PREC_BIT_XOR,
            BinOp::BitAnd => PREC_BIT_AND,
            BinOp::Shl | BinOp::Shr => PREC_SHIFT,
            BinOp::Add | BinOp::Sub => PREC_ADD,
            BinOp::Mul | BinOp::Div | BinOp::Mod => PREC_MUL,
        },
        ExprKind::Unary { .. } => PREC_UNARY,
        ExprKind::Try(_)
        | ExprKind::Field { .. }
        | ExprKind::TupleIndex { .. }
        | ExprKind::Index { .. }
        | ExprKind::IndexMulti { .. }
        | ExprKind::Slice { .. }
        | ExprKind::Call { .. } => PREC_POSTFIX,
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::FStr(_)
        | ExprKind::Unit
        | ExprKind::Ident(_)
        | ExprKind::List(_)
        | ExprKind::Tuple(_)
        | ExprKind::Map(_)
        | ExprKind::Set(_)
        | ExprKind::StructLit { .. } => PREC_ATOM,
    }
}

fn fmt_expr(
    expr: &Expr,
    min_prec: u8,
    indent: usize,
    no_struct_lit: bool,
    out: &mut String,
) {
    let prec = expr_prec(&expr.kind);
    let needs_parens = prec < min_prec
        || (no_struct_lit && matches!(expr.kind, ExprKind::StructLit { .. }));

    if needs_parens {
        out.push('(');
        fmt_expr_inner(&expr.kind, indent, false, out);
        out.push(')');
    } else {
        fmt_expr_inner(&expr.kind, indent, no_struct_lit, out);
    }
}

fn fmt_expr_inner(
    kind: &ExprKind,
    indent: usize,
    no_struct_lit: bool,
    out: &mut String,
) {
    match kind {
        ExprKind::Int(n) => {
            let _ = write!(out, "{}", n);
        }
        ExprKind::Float(v) => {
            let s = format!("{}", v);
            if v.is_finite() && !s.contains('.') && !s.contains('e') && !s.contains('E') {
                out.push_str(&s);
                out.push_str(".0");
            } else {
                out.push_str(&s);
            }
        }
        ExprKind::Bool(b) => {
            out.push_str(if *b { "true" } else { "false" });
        }
        ExprKind::Str(s) => {
            fmt_string_lit(s, out);
        }
        ExprKind::FStr(parts) => {
            fmt_fstr_lit(parts, indent, out);
        }
        ExprKind::Unit => out.push_str("()"),
        ExprKind::Ident(name) => out.push_str(name),
        ExprKind::List(elems) => {
            out.push('[');
            for (i, e) in elems.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                fmt_expr(e, PREC_LOWEST, indent, false, out);
            }
            out.push(']');
        }
        ExprKind::Tuple(elems) => {
            out.push('(');
            for (i, e) in elems.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                fmt_expr(e, PREC_LOWEST, indent, false, out);
            }
            out.push(')');
        }
        ExprKind::Map(entries) => {
            if entries.is_empty() {
                out.push_str("{:}");
            } else {
                out.push_str("{ ");
                for (i, (k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    fmt_expr(k, PREC_LOWEST, indent, false, out);
                    out.push_str(": ");
                    fmt_expr(v, PREC_LOWEST, indent, false, out);
                }
                out.push_str(" }");
            }
        }
        ExprKind::Set(elems) => {
            if elems.is_empty() {
                out.push_str("#{}");
            } else {
                out.push_str("#{ ");
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    fmt_expr(e, PREC_LOWEST, indent, false, out);
                }
                out.push_str(" }");
            }
        }
        ExprKind::StructLit {
            name,
            type_args,
            fields,
        } => {
            out.push_str(name);
            fmt_type_args(type_args, out);
            out.push(' ');
            if fields.is_empty() {
                out.push_str("{}");
                return;
            }
            let rendered: Vec<(&str, String)> = fields
                .iter()
                .map(|(fname, val)| {
                    let mut s = String::new();
                    fmt_expr(val, PREC_LOWEST, indent + 1, false, &mut s);
                    (fname.as_str(), s)
                })
                .collect();
            let multiline = rendered.len() > 3
                || rendered.iter().any(|(_, v)| v.contains('\n'))
                || rendered
                    .iter()
                    .map(|(k, v)| k.len() + 2 + v.len())
                    .sum::<usize>()
                    > 60;
            if !multiline {
                out.push_str("{ ");
                for (i, (fname, val)) in rendered.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    let _ = write!(out, "{}: {}", fname, val);
                }
                out.push_str(" }");
            } else {
                out.push_str("{\n");
                for (fname, val) in &rendered {
                    push_indent(out, indent + 1);
                    let _ = write!(out, "{}: {}\n", fname, val);
                }
                push_indent(out, indent);
                out.push('}');
            }
        }
        ExprKind::Field { base, name } => {
            fmt_expr(base, PREC_POSTFIX, indent, no_struct_lit, out);
            out.push('.');
            out.push_str(name);
        }
        ExprKind::TupleIndex { base, index } => {
            fmt_expr(base, PREC_POSTFIX, indent, no_struct_lit, out);
            let _ = write!(out, ".{}", index);
        }
        ExprKind::Index { base, index } => {
            fmt_expr(base, PREC_POSTFIX, indent, no_struct_lit, out);
            out.push('[');
            fmt_expr(index, PREC_LOWEST, indent, false, out);
            out.push(']');
        }
        ExprKind::IndexMulti { base, indices } => {
            fmt_expr(base, PREC_POSTFIX, indent, no_struct_lit, out);
            out.push('[');
            for (i, idx) in indices.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                fmt_expr(idx, PREC_LOWEST, indent, false, out);
            }
            out.push(']');
        }
        ExprKind::Slice {
            base,
            start,
            end,
            step,
        } => {
            fmt_expr(base, PREC_POSTFIX, indent, no_struct_lit, out);
            out.push('[');
            if let Some(s) = start {
                fmt_expr(s, PREC_LOWEST, indent, false, out);
            }
            out.push(':');
            if let Some(e) = end {
                fmt_expr(e, PREC_LOWEST, indent, false, out);
            }
            if let Some(st) = step {
                out.push(':');
                fmt_expr(st, PREC_LOWEST, indent, false, out);
            }
            out.push(']');
        }
        ExprKind::Call {
            callee,
            type_args,
            args,
        } => {
            fmt_expr(callee, PREC_POSTFIX, indent, no_struct_lit, out);
            fmt_type_args(type_args, out);
            out.push('(');
            for (i, arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                fmt_expr(arg, PREC_LOWEST, indent, false, out);
            }
            out.push(')');
        }
        ExprKind::Unary { op, expr } => match op {
            UnaryOp::Neg => {
                out.push('-');
                if matches!(expr.kind, ExprKind::Unary { op: UnaryOp::Neg, .. }) {
                    out.push('(');
                    fmt_expr(expr, PREC_LOWEST, indent, false, out);
                    out.push(')');
                } else {
                    fmt_expr(expr, PREC_UNARY, indent, no_struct_lit, out);
                }
            }
            UnaryOp::Not => {
                out.push_str("not ");
                fmt_expr(expr, PREC_UNARY, indent, no_struct_lit, out);
            }
            UnaryOp::BitNot => {
                out.push('~');
                fmt_expr(expr, PREC_UNARY, indent, no_struct_lit, out);
            }
        },
        ExprKind::Binary { op, left, right } => {
            let prec = expr_prec(kind);
            fmt_expr(left, prec, indent, no_struct_lit, out);
            let _ = write!(out, " {} ", bin_op_str(*op));
            fmt_expr(right, prec + 1, indent, no_struct_lit, out);
        }
        ExprKind::Try(inner) => {
            fmt_expr(inner, PREC_POSTFIX, indent, no_struct_lit, out);
            out.push('?');
        }
        ExprKind::Catch {
            expr,
            err_var,
            handler,
        } => {
            fmt_expr(expr, PREC_CATCH, indent, no_struct_lit, out);
            let _ = write!(out, " catch {} ", err_var);
            fmt_block(handler, indent, out);
        }
        ExprKind::NullCoalesce { expr, fallback } => {
            fmt_expr(expr, PREC_COALESCE + 1, indent, no_struct_lit, out);
            out.push_str(" ?? ");
            fmt_expr(fallback, PREC_COALESCE, indent, no_struct_lit, out);
        }
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            out.push_str("if ");
            fmt_expr(cond, PREC_LOWEST, indent, true, out);
            out.push(' ');
            fmt_block(then_block, indent, out);
            if let Some(eb) = else_block {
                if eb.stmts.len() == 1 {
                    if let Stmt::Expr(Expr {
                        kind: ExprKind::If { .. },
                        ..
                    }) = &eb.stmts[0]
                    {
                        out.push_str(" else ");
                        fmt_stmt(&eb.stmts[0], indent, out);
                        return;
                    }
                }
                out.push_str(" else ");
                fmt_block(eb, indent, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            out.push_str("match ");
            fmt_expr(scrutinee, PREC_LOWEST, indent, true, out);
            out.push_str(" {");
            if arms.is_empty() {
                out.push('}');
                return;
            }
            out.push('\n');
            for arm in arms {
                push_indent(out, indent + 1);
                fmt_pattern(&arm.pattern, out);
                out.push_str(" => ");
                if let ExprKind::Block(blk) = &arm.body.kind {
                    fmt_block(blk, indent + 1, out);
                } else {
                    fmt_expr(&arm.body, PREC_LOWEST, indent + 1, false, out);
                }
                out.push('\n');
            }
            push_indent(out, indent);
            out.push('}');
        }
        ExprKind::With { overrides, body } => {
            out.push_str("with ");
            for (i, ov) in overrides.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{}.{}(", ov.cap, ov.method);
                for (j, arg) in ov.args.iter().enumerate() {
                    if j > 0 {
                        out.push_str(", ");
                    }
                    fmt_expr(arg, PREC_LOWEST, indent, false, out);
                }
                out.push(')');
            }
            out.push(' ');
            fmt_block(body, indent, out);
        }
        ExprKind::Scope { body } => {
            out.push_str("scope ");
            fmt_block(body, indent, out);
        }
        ExprKind::Spawn { expr } => {
            out.push_str("spawn ");
            fmt_expr(expr, PREC_LOWEST, indent, no_struct_lit, out);
        }
        ExprKind::Closure {
            params,
            ret_type,
            body,
        } => {
            if params.is_empty() {
                out.push_str("||");
            } else {
                out.push('|');
                for (i, p) in params.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&p.name);
                    if let Some(ty) = &p.ty {
                        out.push_str(": ");
                        fmt_type_expr(ty, out);
                    }
                }
                out.push('|');
            }
            if let Some(ret) = ret_type {
                out.push_str(" -> ");
                fmt_type_expr(ret, out);
            }
            out.push(' ');
            if let ExprKind::Block(blk) = &body.kind {
                fmt_block(blk, indent, out);
            } else {
                fmt_expr(body, PREC_LOWEST, indent, no_struct_lit, out);
            }
        }
        ExprKind::Block(blk) => {
            fmt_block(blk, indent, out);
        }
    }
}

fn fmt_pattern(pat: &Pattern, out: &mut String) {
    match pat {
        Pattern::Wildcard(_) => out.push('_'),
        Pattern::Ident(name, _) => out.push_str(name),
        Pattern::Int(n, _) => {
            let _ = write!(out, "{}", n);
        }
        Pattern::Bool(b, _) => out.push_str(if *b { "true" } else { "false" }),
        Pattern::Str(s, _) => fmt_string_lit(s, out),
        Pattern::Variant {
            enum_name,
            variant_name,
            bindings,
            ..
        } => {
            if let Some(en) = enum_name {
                out.push_str(en);
                out.push('.');
            }
            out.push_str(variant_name);
            if !bindings.is_empty() {
                out.push('(');
                for (i, b) in bindings.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    fmt_pattern(b, out);
                }
                out.push(')');
            }
        }
        Pattern::Tuple(elems, _) => {
            out.push('(');
            for (i, e) in elems.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                fmt_pattern(e, out);
            }
            out.push(')');
        }
    }
}

fn push_escaped_str_char(ch: char, out: &mut String) {
    match ch {
        '\n' => out.push_str("\\n"),
        '\r' => out.push_str("\\r"),
        '\t' => out.push_str("\\t"),
        '\\' => out.push_str("\\\\"),
        '"' => out.push_str("\\\""),
        '\0' => out.push_str("\\0"),
        c => out.push(c),
    }
}

fn fmt_string_lit(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        push_escaped_str_char(ch, out);
    }
    out.push('"');
}

fn fmt_fstr_lit(parts: &[FStrPart], indent: usize, out: &mut String) {
    out.push_str("f\"");
    for part in parts {
        match part {
            FStrPart::Literal(s) => {
                for ch in s.chars() {
                    match ch {
                        '{' => out.push_str("{{"),
                        '}' => out.push_str("}}"),
                        c => push_escaped_str_char(c, out),
                    }
                }
            }
            FStrPart::Expr(e) => {
                out.push('{');
                fmt_expr(e, PREC_LOWEST, indent, false, out);
                out.push('}');
            }
        }
    }
    out.push('"');
}

fn bin_op_str(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::Eq => "==",
        BinOp::Neq => "!=",
        BinOp::Lt => "<",
        BinOp::Lte => "<=",
        BinOp::Gt => ">",
        BinOp::Gte => ">=",
        BinOp::In => "in",
        BinOp::NotIn => "not in",
        BinOp::And => "and",
        BinOp::Or => "or",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fmt_idempotent_full_program() {
        let input = r#"type UserId=distinct Str where len>0
type Port = distinct Int where 1..65535
struct User{id:UserId,name:Str,age:Int}
enum Status{Active,Suspended(reason:Str),Pair(Int,Str)}
error AppErr{NotFound(key:Str),DivisionByZero}
fn divide(a:Int,b:Int)->Int!AppErr uses(Io,Clock)
requires b!=0
ensures result*b==a
{
let mut x=a/b
let y=(1+2)*3
let z=1+2*3
let u=User{id:UserId("u1"),name:"a",age:10}
let opt=u.age??0
let v=risk()? catch e{return 0}
with Clock.fixed(100){
if x>0{Io.println("pos")}else if x==0{Io.println("zero")}else{Io.println("neg")}
}
match Status.Active{
Status.Active=>1
Status.Suspended(r)=>{
Io.println(r)
0
}
_=>2
}
for i in 0..10{continue}
while x>0{x=x-1}
loop{break}
return x
}
test "sample"{let p=Port(8080)}
"#;
        let formatted = format_source(input).expect("format_source should succeed");
        let reformatted = format_source(&formatted).expect("reformat should succeed");
        assert_eq!(formatted, reformatted, "formatting must be idempotent");
        assert!(formatted.contains("type UserId = distinct Str where len > 0"));
        assert!(formatted.contains("    id: UserId\n    name: Str\n    age: Int"));
        assert!(formatted.contains("    Pair(Int, Str)"));
        assert!(formatted.contains("fn divide(a: Int, b: Int) -> Int ! AppErr uses (Io, Clock)"));
        assert!(formatted.contains("    requires b != 0"));
        assert!(formatted.contains("    ensures result * b == a"));
        assert!(formatted.contains("    let y = (1 + 2) * 3"));
        assert!(formatted.contains("    let z = 1 + 2 * 3"));
        assert!(formatted.contains("    } else if x == 0 {"));
    }

    #[test]
    fn fmt_preserves_float_and_escapes() {
        let src = "fn f() -> Float {\nlet s = \"a\\nb\\t\\\"c\\\\\\0\"\nreturn 3.0\n}\n";
        let formatted = format_source(src).unwrap();
        assert!(formatted.contains("return 3.0"));
        assert!(formatted.contains(r#""a\nb\t\"c\\\0""#));
        let reformatted = format_source(&formatted).unwrap();
        assert_eq!(formatted, reformatted);
    }

    #[test]
    fn fmt_errors_on_invalid_source() {
        let err = format_source("fn broken( { }").unwrap_err();
        assert!(err.has_errors());
        let lex_err = format_source("let x = @").unwrap_err();
        assert!(lex_err.has_errors());
    }

    #[test]
    fn fmt_precedence_and_no_struct_lit_roundtrip() {
        let src = r#"fn g(a: Int, b: Int, c: Int) -> Int {
    let x = a - (b - c)
    let y = (-a)?
    if (Box { val: 1 } == Box { val: 1 }) {
        return x
    }
    return y
}
"#;
        let formatted = format_source(src).unwrap();
        assert!(formatted.contains("a - (b - c)"));
        assert!(formatted.contains("(-a)?"));
        assert!(formatted.contains("if (Box { val: 1 }) == (Box { val: 1 }) {"));
        let reformatted = format_source(&formatted).unwrap();
        assert_eq!(formatted, reformatted);
    }

    #[test]
    fn fmt_v02_features_idempotent() {
        let input = r#"import "a.mon"
import "b/c.mon" as bc
pub type Id=distinct Str where len>0
pub struct Box[T:Display]{value:T}
pub enum Either[A,B]{Left(A),Right(B)}
pub error MyErr{Fail(msg:Str)}
pub trait Show{
fn show(self)->Str uses(Io)
fn bump(mut self,mut delta:Int)->Int!MyErr
}
impl[T:Display] Show for Box[T]{
fn show(self)->Str uses(Io){
return "box"
}
fn bump(mut self,mut delta:Int)->Int!MyErr
requires delta>0
{
return delta
}
}
pub fn run[T](raw:Str,xs:List[Int])->Int{
let u=Json.decode[Box[Int]](raw)
let b=Box[Int]{value:1}
let x=identity[Int](xs[0]??0)
let r=scope{
let t=spawn identity[Int](1)
let v=(spawn identity[Int](2)).join()
t.join()+v
}
return r+x
}
"#;
        let formatted = format_source(input).expect("v0.2 format_source should succeed");
        let reformatted = format_source(&formatted).expect("v0.2 reformat should succeed");
        assert_eq!(formatted, reformatted, "v0.2 formatting must be idempotent");
        assert!(formatted.contains("import \"a.mon\""));
        assert!(formatted.contains("import \"b/c.mon\" as bc"));
        assert!(formatted.contains("pub type Id = distinct Str where len > 0"));
        assert!(formatted.contains("pub struct Box[T: Display] {"));
        assert!(formatted.contains("pub enum Either[A, B] {"));
        assert!(formatted.contains("pub error MyErr {"));
        assert!(formatted.contains("pub trait Show {"));
        assert!(formatted.contains("    fn show(self) -> Str uses (Io)"));
        assert!(formatted.contains("    fn bump(mut self, mut delta: Int) -> Int ! MyErr"));
        assert!(formatted.contains("impl[T: Display] Show for Box[T] {"));
        assert!(formatted.contains("        requires delta > 0\n    {"));
        assert!(formatted.contains("pub fn run[T](raw: Str, xs: List[Int]) -> Int {"));
        assert!(formatted.contains("    let u = Json.decode[Box[Int]](raw)"));
        assert!(formatted.contains("    let b = Box[Int] { value: 1 }"));
        assert!(formatted.contains("    let x = identity[Int](xs[0] ?? 0)"));
        assert!(formatted.contains("    let r = scope {"));
        assert!(formatted.contains("        let t = spawn identity[Int](1)"));
        assert!(formatted.contains("        let v = (spawn identity[Int](2)).join()"));
    }

    #[test]
    fn fmt_v03_extern_fn_types_and_closures() {
        let input = r#"extern fn c_rand()->Int32
pub extern "c_abs" fn abs_val(x:Int)->Int
extern fn log_msg(s:Str)
fn run(cb:fn(Int,Str)->Bool,notify:fn(Str),xs:List[Int])->fn()->Int{
let a=||42
let b=|x|x*2
let c=|x:Int,y:Int|->Int{return x+y}
let d=|x|{
let y=x+1
y
}
let e=(|x|x+1)(5)
let m=xs.map(|x|x+1).filter(|x|x>1)
let zb=||->Int{return 42}
let ho=|g:fn(Int)->Int|->fn(Int)->Int{return g}
return a
}
"#;
        let formatted = format_source(input).expect("v0.3 format_source should succeed");
        let reformatted = format_source(&formatted).expect("v0.3 reformat should succeed");
        assert_eq!(formatted, reformatted, "v0.3 formatting must be idempotent");
        assert!(formatted.contains("extern fn c_rand() -> Int32"));
        assert!(formatted.contains("pub extern \"c_abs\" fn abs_val(x: Int) -> Int"));
        assert!(formatted.contains("extern fn log_msg(s: Str)"));
        assert!(formatted.contains(
            "fn run(cb: fn(Int, Str) -> Bool, notify: fn(Str) -> Unit, xs: List[Int]) -> fn() -> Int {"
        ));
        assert!(formatted.contains("    let a = || 42"));
        assert!(formatted.contains("    let b = |x| x * 2"));
        assert!(formatted.contains("    let c = |x: Int, y: Int| -> Int {\n        return x + y\n    }"));
        assert!(formatted.contains("    let d = |x| {\n        let y = x + 1\n        y\n    }"));
        assert!(formatted.contains("    let e = (|x| x + 1)(5)"));
        assert!(formatted.contains("    let m = xs.map(|x| x + 1).filter(|x| x > 1)"));
        assert!(formatted.contains("    let zb = || -> Int {\n        return 42\n    }"));
        assert!(formatted.contains(
            "    let ho = |g: fn(Int) -> Int| -> fn(Int) -> Int {\n        return g\n    }"
        ));
    }
}
