use std::collections::{BTreeSet, HashMap, HashSet};

use crate::ast::{
    BinOp, Block, CapOverride, EnumDecl, ErrorDecl, Expr, ExprKind, FnDecl, ForIter, Item,
    MatchArm, Pattern, Program, RefineTarget, Refinement, Stmt, StructDecl, TestDecl,
    TypeAliasDecl, TypeExpr, UnaryOp, Variant,
};
use crate::diag::{Diagnostic, DiagnosticBag};
use crate::span::Span;
use crate::types::{
    CheckedProgram, EnumInfo, FnSig, StructInfo, Type, TypeAliasInfo, VariantInfo,
};

const VALID_CAPS: &[&str] = &["Io", "Clock", "Env", "Rand", "Net", "Fs"];
const BUILTIN_TYPES: &[&str] = &[
    "Int", "Float", "Bool", "Str", "Unit", "List", "Option", "Result",
];
const BUILTIN_FNS: &[&str] = &["assert", "assert_eq"];

pub fn check(program: &Program) -> (CheckedProgram, DiagnosticBag) {
    let mut checker = Checker::new(program.clone());
    checker.collect_declarations(program);
    checker.check_items(program);
    (checker.checked, checker.diags)
}

#[derive(Debug, Clone)]
struct VarInfo {
    ty: Type,
    mutable: bool,
    used: bool,
    span: Span,
    is_param: bool,
    suppress_unused: bool,
}

#[derive(Debug, Clone, Copy)]
struct StmtOutcome {
    diverges: bool,
}

struct Checker {
    checked: CheckedProgram,
    diags: DiagnosticBag,
    scopes: Vec<HashMap<String, VarInfo>>,
    allowed_caps: BTreeSet<String>,
    current_fn_name: Option<String>,
    current_fn_uses: BTreeSet<String>,
    fn_ret_type: Type,
    fn_err_type: Option<Type>,
    in_test: bool,
    in_contract: bool,
    loop_depth: usize,
    raw_type_aliases: HashMap<String, TypeAliasDecl>,
    raw_structs: HashMap<String, StructDecl>,
    raw_enums: HashMap<String, EnumDecl>,
    raw_errors: HashMap<String, ErrorDecl>,
    raw_fns: HashMap<String, FnDecl>,
}

impl Checker {
    fn new(program: Program) -> Self {
        Self {
            checked: CheckedProgram {
                program,
                type_aliases: HashMap::new(),
                structs: HashMap::new(),
                enums: HashMap::new(),
                errors: HashMap::new(),
                functions: HashMap::new(),
                node_types: HashMap::new(),
                node_errors: HashMap::new(),
            },
            diags: DiagnosticBag::new(),
            scopes: Vec::new(),
            allowed_caps: BTreeSet::new(),
            current_fn_name: None,
            current_fn_uses: BTreeSet::new(),
            fn_ret_type: Type::Unit,
            fn_err_type: None,
            in_test: false,
            in_contract: false,
            loop_depth: 0,
            raw_type_aliases: HashMap::new(),
            raw_structs: HashMap::new(),
            raw_enums: HashMap::new(),
            raw_errors: HashMap::new(),
            raw_fns: HashMap::new(),
        }
    }

    fn span_key(span: Span) -> (usize, usize) {
        (span.start, span.end)
    }

    fn record_node_type(&mut self, span: Span, ty: &Type) {
        self.checked.node_types.insert(Self::span_key(span), ty.clone());
    }

    fn record_node_error(&mut self, span: Span, err_ty: &Type) {
        self.checked
            .node_errors
            .insert(Self::span_key(span), err_ty.clone());
    }

    // -------------------------------------------------------------------------
    // Pass 1: Symbol Collection & Type Resolution
    // -------------------------------------------------------------------------

    fn collect_declarations(&mut self, program: &Program) {
        let mut declared_types: HashMap<String, Span> = HashMap::new();

        for item in &program.items {
            match item {
                Item::TypeAlias(decl) => {
                    if self.check_dup_type(&decl.name, decl.span, &mut declared_types) {
                        self.raw_type_aliases.insert(decl.name.clone(), decl.clone());
                    }
                }
                Item::Struct(decl) => {
                    if self.check_dup_type(&decl.name, decl.span, &mut declared_types) {
                        self.raw_structs.insert(decl.name.clone(), decl.clone());
                    }
                }
                Item::Enum(decl) => {
                    if self.check_dup_type(&decl.name, decl.span, &mut declared_types) {
                        self.raw_enums.insert(decl.name.clone(), decl.clone());
                    }
                }
                Item::ErrorDecl(decl) => {
                    if self.check_dup_type(&decl.name, decl.span, &mut declared_types) {
                        self.raw_errors.insert(decl.name.clone(), decl.clone());
                    }
                }
                Item::Fn(decl) => {
                    if BUILTIN_FNS.contains(&decl.name.as_str()) {
                        self.diags.push(
                            Diagnostic::error(
                                "E0101",
                                "duplicate-symbol",
                                decl.span,
                                format!("cannot redefine built-in function `{}`", decl.name),
                            )
                            .with_hint(format!("choose a name other than `{}`", decl.name)),
                        );
                    } else if self.raw_fns.contains_key(&decl.name) {
                        self.diags.push(
                            Diagnostic::error(
                                "E0101",
                                "duplicate-symbol",
                                decl.span,
                                format!("duplicate function declaration `{}`", decl.name),
                            )
                            .with_hint(format!("rename or remove the duplicate `fn {}`", decl.name)),
                        );
                    } else {
                        self.raw_fns.insert(decl.name.clone(), decl.clone());
                    }
                }
                Item::Test(_) => {}
            }
        }

        // Resolve type aliases (with cycle detection)
        let alias_names: Vec<String> = self.raw_type_aliases.keys().cloned().collect();
        let mut visiting = HashSet::new();
        for name in alias_names {
            self.resolve_type_alias(&name, &mut visiting);
        }

        // Resolve structs
        let struct_list: Vec<StructDecl> = self.raw_structs.values().cloned().collect();
        for decl in struct_list {
            let mut seen_fields = HashSet::new();
            let mut fields = Vec::with_capacity(decl.fields.len());
            for f in &decl.fields {
                if !seen_fields.insert(f.name.clone()) {
                    self.diags.push(
                        Diagnostic::error(
                            "E0101",
                            "duplicate-symbol",
                            f.span,
                            format!("duplicate field `{}` in struct `{}`", f.name, decl.name),
                        )
                        .with_hint("each struct field must have a unique name"),
                    );
                    continue;
                }
                let ty = self.resolve_type_expr(&f.ty);
                fields.push((f.name.clone(), ty));
            }
            self.checked.structs.insert(
                decl.name.clone(),
                StructInfo {
                    name: decl.name,
                    fields,
                },
            );
        }

        // Resolve enums
        let enum_list: Vec<EnumDecl> = self.raw_enums.values().cloned().collect();
        for decl in enum_list {
            let variants = self.resolve_variants(&decl.name, "enum", &decl.variants);
            self.checked.enums.insert(
                decl.name.clone(),
                EnumInfo {
                    name: decl.name,
                    variants,
                },
            );
        }

        // Resolve errors
        let error_list: Vec<ErrorDecl> = self.raw_errors.values().cloned().collect();
        for decl in error_list {
            let variants = self.resolve_variants(&decl.name, "error", &decl.variants);
            self.checked.errors.insert(
                decl.name.clone(),
                EnumInfo {
                    name: decl.name,
                    variants,
                },
            );
        }

        // Resolve function signatures
        let fn_list: Vec<FnDecl> = self.raw_fns.values().cloned().collect();
        for decl in fn_list {
            let mut seen_params = HashSet::new();
            let mut params = Vec::with_capacity(decl.params.len());
            for p in &decl.params {
                if !seen_params.insert(p.name.clone()) {
                    self.diags.push(
                        Diagnostic::error(
                            "E0101",
                            "duplicate-symbol",
                            p.span,
                            format!("duplicate parameter `{}` in function `{}`", p.name, decl.name),
                        )
                        .with_hint("each parameter must have a unique name"),
                    );
                    continue;
                }
                let ty = self.resolve_type_expr(&p.ty);
                params.push((p.name.clone(), ty));
            }
            let ret = match &decl.ret_type {
                Some(te) => self.resolve_type_expr(te),
                None => Type::Unit,
            };
            let err = decl.err_type.as_ref().map(|te| self.resolve_type_expr(te));
            let mut uses = BTreeSet::new();
            for cap in &decl.uses {
                if !VALID_CAPS.contains(&cap.as_str()) {
                    self.diags.push(
                        Diagnostic::error(
                            "E0401",
                            "invalid-capability",
                            decl.span,
                            format!("unknown capability `{}` in function `{}`", cap, decl.name),
                        )
                        .with_hint(format!("valid capabilities are: {}", VALID_CAPS.join(", "))),
                    );
                } else {
                    uses.insert(cap.clone());
                }
            }
            self.checked.functions.insert(
                decl.name.clone(),
                FnSig {
                    name: decl.name,
                    params,
                    ret,
                    err,
                    uses,
                },
            );
        }
    }

    fn check_dup_type(
        &mut self,
        name: &str,
        span: Span,
        declared_types: &mut HashMap<String, Span>,
    ) -> bool {
        if BUILTIN_TYPES.contains(&name) {
            self.diags.push(
                Diagnostic::error(
                    "E0101",
                    "duplicate-symbol",
                    span,
                    format!("cannot redefine built-in type `{}`", name),
                )
                .with_hint(format!("choose a name other than built-in `{}`", name)),
            );
            return false;
        }
        if declared_types.contains_key(name) {
            self.diags.push(
                Diagnostic::error(
                    "E0101",
                    "duplicate-symbol",
                    span,
                    format!("duplicate type declaration `{}`", name),
                )
                .with_hint(format!("rename or remove the duplicate declaration `{}`", name)),
            );
            return false;
        }
        declared_types.insert(name.to_string(), span);
        true
    }

    fn resolve_variants(
        &mut self,
        owner: &str,
        kind: &str,
        variants: &[Variant],
    ) -> Vec<VariantInfo> {
        let mut seen = HashSet::new();
        let mut out = Vec::with_capacity(variants.len());
        for v in variants {
            if !seen.insert(v.name.clone()) {
                self.diags.push(
                    Diagnostic::error(
                        "E0101",
                        "duplicate-symbol",
                        v.span,
                        format!("duplicate variant `{}` in {} `{}`", v.name, kind, owner),
                    )
                    .with_hint("each variant must have a unique name"),
                );
                continue;
            }
            let mut fields = Vec::with_capacity(v.fields.len());
            for f in &v.fields {
                fields.push((f.name.clone(), self.resolve_type_expr(&f.ty)));
            }
            out.push(VariantInfo {
                name: v.name.clone(),
                fields,
            });
        }
        out
    }

    fn resolve_type_alias(&mut self, name: &str, visiting: &mut HashSet<String>) -> Option<TypeAliasInfo> {
        if let Some(info) = self.checked.type_aliases.get(name) {
            return Some(info.clone());
        }
        let decl = self.raw_type_aliases.get(name)?.clone();
        if !visiting.insert(name.to_string()) {
            self.diags.push(
                Diagnostic::error(
                    "E0204",
                    "cyclic-type",
                    decl.span,
                    format!("cyclic type alias `{}`", name),
                )
                .with_hint("break the recursive cycle between type aliases"),
            );
            let info = TypeAliasInfo {
                name: decl.name.clone(),
                distinct: decl.distinct,
                base: Type::Unknown,
                refinement: decl.refinement.clone(),
            };
            self.checked.type_aliases.insert(name.to_string(), info.clone());
            return Some(info);
        }

        let base = self.resolve_type_expr_with_visiting(&decl.base, visiting);
        visiting.remove(name);

        if let Some(refinement) = &decl.refinement {
            self.validate_refinement(name, &base, refinement);
        }

        let info = TypeAliasInfo {
            name: decl.name.clone(),
            distinct: decl.distinct,
            base,
            refinement: decl.refinement.clone(),
        };
        self.checked.type_aliases.insert(name.to_string(), info.clone());
        Some(info)
    }

    fn validate_refinement(&mut self, alias_name: &str, base: &Type, refinement: &Refinement) {
        let root_base = self.resolve_base_including_alias(base);
        match refinement {
            Refinement::Range { min, max, inclusive, span } => {
                if root_base != Type::Int && root_base != Type::Unknown {
                    self.diags.push(
                        Diagnostic::error(
                            "E0204",
                            "invalid-refinement",
                            *span,
                            format!(
                                "range refinement on `{}` requires base type `Int`, found `{}`",
                                alias_name,
                                base.display_name()
                            ),
                        ),
                    );
                }
                let empty = if *inclusive { min > max } else { min >= max };
                if empty {
                    self.diags.push(
                        Diagnostic::error(
                            "E0301",
                            "invalid-refinement",
                            *span,
                            format!("range refinement on `{}` is empty", alias_name),
                        ),
                    );
                }
            }
            Refinement::Predicate { target, op, span, .. } => {
                match target {
                    RefineTarget::It => {
                        if root_base != Type::Int && root_base != Type::Unknown {
                            self.diags.push(
                                Diagnostic::error(
                                    "E0204",
                                    "invalid-refinement",
                                    *span,
                                    format!(
                                        "`it` refinement on `{}` requires base type `Int`, found `{}`",
                                        alias_name,
                                        base.display_name()
                                    ),
                                ),
                            );
                        }
                    }
                    RefineTarget::Len => {
                        let ok = matches!(root_base, Type::Str | Type::List(_) | Type::Unknown);
                        if !ok {
                            self.diags.push(
                                Diagnostic::error(
                                    "E0204",
                                    "invalid-refinement",
                                    *span,
                                    format!(
                                        "`len` refinement on `{}` requires `Str` or `List`, found `{}`",
                                        alias_name,
                                        base.display_name()
                                    ),
                                ),
                            );
                        }
                    }
                }
                if !matches!(
                    op,
                    BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte
                ) {
                    self.diags.push(
                        Diagnostic::error(
                            "E0204",
                            "invalid-refinement",
                            *span,
                            "refinement predicate operator must be a comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`)",
                        ),
                    );
                }
            }
        }
    }

    fn resolve_base_including_alias(&self, ty: &Type) -> Type {
        self.checked.resolve_base_type(ty)
    }

    fn resolve_type_expr(&mut self, te: &TypeExpr) -> Type {
        let mut visiting = HashSet::new();
        self.resolve_type_expr_with_visiting(te, &mut visiting)
    }

    fn resolve_type_expr_with_visiting(
        &mut self,
        te: &TypeExpr,
        visiting: &mut HashSet<String>,
    ) -> Type {
        match te {
            TypeExpr::Unit(_) => Type::Unit,
            TypeExpr::Named { name, args, span } => match name.as_str() {
                "Int" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::Int
                }
                "Float" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::Float
                }
                "Bool" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::Bool
                }
                "Str" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::Str
                }
                "Unit" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::Unit
                }
                "List" => {
                    if self.expect_type_arity(name, 1, args.len(), *span) {
                        let inner = self.resolve_type_expr_with_visiting(&args[0], visiting);
                        Type::List(Box::new(inner))
                    } else {
                        Type::List(Box::new(Type::Unknown))
                    }
                }
                "Option" => {
                    if self.expect_type_arity(name, 1, args.len(), *span) {
                        let inner = self.resolve_type_expr_with_visiting(&args[0], visiting);
                        Type::Option(Box::new(inner))
                    } else {
                        Type::Option(Box::new(Type::Unknown))
                    }
                }
                "Result" => {
                    if self.expect_type_arity(name, 2, args.len(), *span) {
                        let ok = self.resolve_type_expr_with_visiting(&args[0], visiting);
                        let err = self.resolve_type_expr_with_visiting(&args[1], visiting);
                        Type::Result(Box::new(ok), Box::new(err))
                    } else {
                        Type::Result(Box::new(Type::Unknown), Box::new(Type::Unknown))
                    }
                }
                _ => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    if self.raw_type_aliases.contains_key(name) {
                        if let Some(info) = self.resolve_type_alias(name, visiting) {
                            if info.distinct {
                                Type::Distinct(name.clone())
                            } else {
                                info.base
                            }
                        } else {
                            Type::Unknown
                        }
                    } else if self.raw_structs.contains_key(name) {
                        Type::Struct(name.clone())
                    } else if self.raw_enums.contains_key(name) {
                        Type::Enum(name.clone())
                    } else if self.raw_errors.contains_key(name) {
                        Type::Error(name.clone())
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                "E0102",
                                "undefined-type",
                                *span,
                                format!("unknown type `{}`", name),
                            )
                            .with_hint("check the spelling or declare the type before using it"),
                        );
                        Type::Unknown
                    }
                }
            },
        }
    }

    fn expect_type_arity(&mut self, name: &str, expected: usize, actual: usize, span: Span) -> bool {
        if expected != actual {
            self.diags.push(
                Diagnostic::error(
                    "E0204",
                    "type-arity-mismatch",
                    span,
                    format!(
                        "type `{}` expects {} type argument(s), found {}",
                        name, expected, actual
                    ),
                ),
            );
            false
        } else {
            true
        }
    }

    // -------------------------------------------------------------------------
    // Pass 2: Functions & Tests
    // -------------------------------------------------------------------------

    fn check_items(&mut self, program: &Program) {
        for item in &program.items {
            match item {
                Item::Fn(decl) => self.check_fn(decl),
                Item::Test(decl) => self.check_test(decl),
                _ => {}
            }
        }
    }

    fn check_fn(&mut self, decl: &FnDecl) {
        let Some(sig) = self.checked.functions.get(&decl.name).cloned() else {
            return;
        };

        self.scopes.clear();
        self.push_scope();
        self.current_fn_name = Some(decl.name.clone());
        self.current_fn_uses = sig.uses.clone();
        self.allowed_caps = sig.uses.clone();
        self.fn_ret_type = sig.ret.clone();
        self.fn_err_type = sig.err.clone();
        self.in_test = false;
        self.in_contract = false;
        self.loop_depth = 0;

        // Bind parameters (only unique ones matching sig.params)
        let mut seen = HashSet::new();
        for p in &decl.params {
            if !seen.insert(p.name.clone()) {
                continue;
            }
            let ty = sig
                .params
                .iter()
                .find(|(n, _)| n == &p.name)
                .map(|(_, t)| t.clone())
                .unwrap_or(Type::Unknown);
            self.scopes.last_mut().unwrap().insert(
                p.name.clone(),
                VarInfo {
                    ty,
                    mutable: false,
                    used: false,
                    span: p.span,
                    is_param: true,
                    suppress_unused: p.name.starts_with('_'),
                },
            );
        }

        // Check requires contracts (pure!)
        if !decl.requires.is_empty() {
            let saved_caps = self.allowed_caps.clone();
            let saved_err = self.fn_err_type.clone();
            self.allowed_caps.clear();
            self.fn_err_type = None;
            self.in_contract = true;
            for req in &decl.requires {
                let req_ty = self.check_expr(req, Some(&Type::Bool));
                self.expect_type(&req_ty, &Type::Bool, req.span, "`requires` contract must evaluate to `Bool`");
            }
            self.in_contract = false;
            self.allowed_caps = saved_caps;
            self.fn_err_type = saved_err;
        }

        // Check ensures contracts (pure, with `result` in scope!)
        if !decl.ensures.is_empty() {
            let saved_caps = self.allowed_caps.clone();
            let saved_err = self.fn_err_type.clone();
            self.allowed_caps.clear();
            self.fn_err_type = None;
            self.in_contract = true;
            self.push_scope();
            self.scopes.last_mut().unwrap().insert(
                "result".to_string(),
                VarInfo {
                    ty: sig.ret.clone(),
                    mutable: false,
                    used: true,
                    span: decl.span,
                    is_param: false,
                    suppress_unused: true,
                },
            );
            for ens in &decl.ensures {
                let ens_ty = self.check_expr(ens, Some(&Type::Bool));
                self.expect_type(&ens_ty, &Type::Bool, ens.span, "`ensures` contract must evaluate to `Bool`");
            }
            self.pop_scope();
            self.in_contract = false;
            self.allowed_caps = saved_caps;
            self.fn_err_type = saved_err;
        }

        // Check body
        let expected_body = if sig.ret == Type::Unit {
            None
        } else {
            Some(sig.ret.clone())
        };
        let (body_ty, outcome) = self.check_block_inner(&decl.body, expected_body.as_ref(), false);
        if sig.ret != Type::Unit && !outcome.diverges {
            self.expect_type(
                &body_ty,
                &sig.ret,
                decl.body.span,
                &format!(
                    "function `{}` must return `{}`",
                    decl.name,
                    sig.ret.display_name()
                ),
            );
        }

        self.pop_scope();
        self.current_fn_name = None;
        self.current_fn_uses.clear();
        self.allowed_caps.clear();
    }

    fn check_test(&mut self, decl: &TestDecl) {
        self.scopes.clear();
        self.push_scope();
        self.current_fn_name = Some(format!("test \"{}\"", decl.name));
        self.current_fn_uses.clear();
        self.allowed_caps = VALID_CAPS.iter().map(|s| (*s).to_string()).collect();
        self.fn_ret_type = Type::Unit;
        self.fn_err_type = None;
        self.in_test = true;
        self.in_contract = false;
        self.loop_depth = 0;

        self.check_block_inner(&decl.body, None, false);

        self.pop_scope();
        self.current_fn_name = None;
        self.allowed_caps.clear();
        self.in_test = false;
    }

    // -------------------------------------------------------------------------
    // Scope & Binding Helpers
    // -------------------------------------------------------------------------

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        if let Some(scope) = self.scopes.pop() {
            let mut entries: Vec<(String, VarInfo)> = scope.into_iter().collect();
            entries.sort_by(|(na, a), (nb, b)| {
                (a.span.start, a.span.line, a.span.col, na)
                    .cmp(&(b.span.start, b.span.line, b.span.col, nb))
            });
            for (name, info) in entries {
                if !info.used && !info.suppress_unused && !name.starts_with('_') {
                    let kind = if info.is_param { "parameter" } else { "variable" };
                    self.diags.push(
                        Diagnostic::error(
                            "E0202",
                            "unused-variable",
                            info.span,
                            format!("unused {} `{}`", kind, name),
                        )
                        .with_hint(format!(
                            "prefix with `_` (e.g. `_{}`) or remove the unused {}",
                            name, kind
                        )),
                    );
                }
            }
        }
    }

    fn bind_var(&mut self, name: &str, ty: Type, mutable: bool, span: Span) {
        if name != "_" && self.scopes.iter().any(|s| s.contains_key(name)) {
            self.diags.push(
                Diagnostic::error(
                    "E0201",
                    "no-shadowing",
                    span,
                    format!("variable `{}` shadows an existing binding in the same function", name),
                )
                .with_hint(format!(
                    "Monster forbids variable shadowing; rename `{}` to a distinct name",
                    name
                )),
            );
        }
        if let Some(top) = self.scopes.last_mut() {
            top.insert(
                name.to_string(),
                VarInfo {
                    ty,
                    mutable,
                    used: false,
                    span,
                    is_param: false,
                    suppress_unused: name.starts_with('_'),
                },
            );
        }
    }

    fn lookup_var(&mut self, name: &str) -> Option<(Type, bool)> {
        for scope in self.scopes.iter_mut().rev() {
            if let Some(info) = scope.get_mut(name) {
                info.used = true;
                return Some((info.ty.clone(), info.mutable));
            }
        }
        None
    }

    fn is_var_in_scope(&self, name: &str) -> bool {
        self.scopes.iter().rev().any(|s| s.contains_key(name))
    }

    // -------------------------------------------------------------------------
    // Statements & Blocks
    // -------------------------------------------------------------------------

    fn check_block(&mut self, block: &Block, expected: Option<&Type>) -> (Type, StmtOutcome) {
        self.check_block_inner(block, expected, true)
    }

    fn check_block_inner(
        &mut self,
        block: &Block,
        expected: Option<&Type>,
        new_scope: bool,
    ) -> (Type, StmtOutcome) {
        if new_scope {
            self.push_scope();
        }
        let mut diverges = false;
        let mut result_ty = Type::Unit;
        let len = block.stmts.len();

        for (i, stmt) in block.stmts.iter().enumerate() {
            let is_last = i + 1 == len;
            let stmt_expected = if is_last { expected } else { None };
            let (ty, outcome) = self.check_stmt(stmt, stmt_expected);
            if outcome.diverges {
                diverges = true;
            }
            if is_last {
                result_ty = ty;
            }
        }

        if new_scope {
            self.pop_scope();
        }
        (result_ty, StmtOutcome { diverges })
    }

    fn check_stmt(&mut self, stmt: &Stmt, expected: Option<&Type>) -> (Type, StmtOutcome) {
        match stmt {
            Stmt::Let {
                name,
                mutable,
                ty,
                value,
                span,
            } => {
                let annot_ty = ty.as_ref().map(|te| self.resolve_type_expr(te));
                let val_ty = self.check_expr(value, annot_ty.as_ref());
                let final_ty = if let Some(ref at) = annot_ty {
                    self.expect_type(
                        &val_ty,
                        at,
                        value.span,
                        &format!("type mismatch in `let {}`", name),
                    );
                    if *at != Type::Unknown {
                        at.clone()
                    } else {
                        val_ty
                    }
                } else {
                    val_ty
                };
                self.bind_var(name, final_ty.clone(), *mutable, *span);
                self.record_node_type(*span, &final_ty);
                (Type::Unit, StmtOutcome { diverges: false })
            }

            Stmt::Assign { target, value, span } => {
                let target_ty = self.check_assign_target(target, *span);
                let val_ty = self.check_expr(value, Some(&target_ty));
                self.expect_type(
                    &val_ty,
                    &target_ty,
                    value.span,
                    "type mismatch in assignment",
                );
                (Type::Unit, StmtOutcome { diverges: false })
            }

            Stmt::Return { value, span } => {
                let ret_target = self.fn_ret_type.clone();
                match value {
                    Some(expr) => {
                        let val_ty = self.check_expr(expr, Some(&ret_target));
                        self.expect_type(
                            &val_ty,
                            &ret_target,
                            *span,
                            "return value type does not match function return type",
                        );
                    }
                    None => {
                        if ret_target != Type::Unit && ret_target != Type::Unknown {
                            self.diags.push(
                                Diagnostic::error(
                                    "E0204",
                                    "type-mismatch",
                                    *span,
                                    format!(
                                        "bare `return` in function returning `{}`",
                                        ret_target.display_name()
                                    ),
                                )
                                .with_hint(format!(
                                    "return a value of type `{}`",
                                    ret_target.display_name()
                                )),
                            );
                        }
                    }
                }
                (Type::Unit, StmtOutcome { diverges: true })
            }

            Stmt::Fail { value, span } => {
                let expected_err = self.fn_err_type.clone();
                let val_ty = self.check_expr(value, expected_err.as_ref());
                self.record_node_error(*span, &val_ty);
                match expected_err {
                    None => {
                        self.diags.push(
                            Diagnostic::error(
                                "E0402",
                                "error-propagation",
                                *span,
                                "`fail` used in function without `! ErrorType` signature",
                            )
                            .with_hint(format!(
                                "add `! {}` to the enclosing function signature",
                                val_ty.display_name()
                            )),
                        );
                    }
                    Some(ref err_ty) => {
                        if !self.types_compatible(&val_ty, err_ty) {
                            self.diags.push(
                                Diagnostic::error(
                                    "E0402",
                                    "error-propagation",
                                    *span,
                                    format!(
                                        "`fail` error type `{}` does not match declared `! {}`",
                                        val_ty.display_name(),
                                        err_ty.display_name()
                                    ),
                                ),
                            );
                        }
                    }
                }
                (Type::Unit, StmtOutcome { diverges: true })
            }

            Stmt::Break(span) => {
                if self.loop_depth == 0 {
                    self.diags.push(Diagnostic::error(
                        "E0204",
                        "invalid-control-flow",
                        *span,
                        "`break` used outside of a loop",
                    ));
                }
                (Type::Unit, StmtOutcome { diverges: true })
            }

            Stmt::Continue(span) => {
                if self.loop_depth == 0 {
                    self.diags.push(Diagnostic::error(
                        "E0204",
                        "invalid-control-flow",
                        *span,
                        "`continue` used outside of a loop",
                    ));
                }
                (Type::Unit, StmtOutcome { diverges: true })
            }

            Stmt::While { cond, body, .. } => {
                let cond_ty = self.check_expr(cond, Some(&Type::Bool));
                self.expect_type(&cond_ty, &Type::Bool, cond.span, "`while` condition must be `Bool`");
                self.loop_depth += 1;
                self.check_block(body, None);
                self.loop_depth -= 1;
                (Type::Unit, StmtOutcome { diverges: false })
            }

            Stmt::Loop { body, .. } => {
                self.loop_depth += 1;
                self.check_block(body, None);
                self.loop_depth -= 1;
                (Type::Unit, StmtOutcome { diverges: false })
            }

            Stmt::For {
                var,
                iter,
                body,
                span,
            } => {
                let elem_ty = match iter {
                    ForIter::Range { start, end, .. } => {
                        let start_ty = self.check_expr(start, Some(&Type::Int));
                        self.expect_type(
                            &start_ty,
                            &Type::Int,
                            start.span,
                            "range start must have type `Int`",
                        );
                        let end_ty = self.check_expr(end, Some(&Type::Int));
                        self.expect_type(
                            &end_ty,
                            &Type::Int,
                            end.span,
                            "range end must have type `Int`",
                        );
                        Type::Int
                    }
                    ForIter::Expr(iter_expr) => {
                        let it_ty = self.check_expr(iter_expr, None);
                        match it_ty {
                            Type::List(inner) => *inner,
                            Type::Unknown => Type::Unknown,
                            other => {
                                self.diags.push(
                                    Diagnostic::error(
                                        "E0204",
                                        "type-mismatch",
                                        iter_expr.span,
                                        format!(
                                            "`for` requires a `List[T]` or integer range, found `{}`",
                                            other.display_name()
                                        ),
                                    ),
                                );
                                Type::Unknown
                            }
                        }
                    }
                };
                self.record_node_type(*span, &elem_ty);
                self.push_scope();
                self.bind_var(var, elem_ty, false, *span);
                self.loop_depth += 1;
                self.check_block_inner(body, None, false);
                self.loop_depth -= 1;
                self.pop_scope();
                (Type::Unit, StmtOutcome { diverges: false })
            }

            Stmt::Expr(expr) => self.check_expr_with_outcome(expr, expected, false),
        }
    }

    fn check_assign_target(&mut self, target: &Expr, assign_span: Span) -> Type {
        match &target.kind {
            ExprKind::Ident(name) => {
                if let Some((ty, mutable)) = self.lookup_var(name) {
                    self.record_node_type(target.span, &ty);
                    if !mutable {
                        self.diags.push(
                            Diagnostic::error(
                                "E0203",
                                "immutable-assign",
                                assign_span,
                                format!("cannot assign to immutable variable `{}`", name),
                            )
                            .with_hint(format!("declare `{}` with `let mut {} = ...`", name, name)),
                        );
                    }
                    ty
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            "E0102",
                            "undefined-variable",
                            target.span,
                            format!("undefined variable `{}`", name),
                        ),
                    );
                    self.record_node_type(target.span, &Type::Unknown);
                    Type::Unknown
                }
            }
            ExprKind::Field { base, name } => {
                let base_ty = self.check_assign_target(base, assign_span);
                let field_ty = match &base_ty {
                    Type::Struct(sname) => {
                        if let Some(info) = self.checked.structs.get(sname) {
                            if let Some((_, fty)) = info.fields.iter().find(|(n, _)| n == name) {
                                fty.clone()
                            } else {
                                self.diags.push(Diagnostic::error(
                                    "E0102",
                                    "unknown-field",
                                    target.span,
                                    format!("struct `{}` has no field `{}`", sname, name),
                                ));
                                Type::Unknown
                            }
                        } else {
                            Type::Unknown
                        }
                    }
                    Type::Distinct(dname) => {
                        self.diags.push(
                            Diagnostic::error(
                                "E0204",
                                "immutable-distinct",
                                assign_span,
                                format!(
                                    "cannot assign directly to field `.{}` of distinct type `{}`",
                                    name, dname
                                ),
                            )
                            .with_hint(format!("construct a new `{}` value instead", dname)),
                        );
                        Type::Unknown
                    }
                    Type::Unknown => Type::Unknown,
                    other => {
                        self.diags.push(Diagnostic::error(
                            "E0204",
                            "invalid-assign-target",
                            target.span,
                            format!("cannot assign to field `{}` of type `{}`", name, other.display_name()),
                        ));
                        Type::Unknown
                    }
                };
                self.record_node_type(target.span, &field_ty);
                field_ty
            }
            ExprKind::Index { .. } => {
                self.check_expr(target, None);
                self.diags.push(
                    Diagnostic::error(
                        "E0204",
                        "invalid-assign-target",
                        assign_span,
                        "cannot assign through list indexing because `list[i]` returns `Option[T]`",
                    ),
                );
                Type::Unknown
            }
            _ => {
                self.check_expr(target, None);
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "invalid-assign-target",
                    assign_span,
                    "invalid assignment target",
                ));
                Type::Unknown
            }
        }
    }

    fn verify_mutable_receiver(&mut self, expr: &Expr, method: &str) {
        match &expr.kind {
            ExprKind::Ident(name) => {
                if let Some((_, mutable)) = self.lookup_var(name) {
                    if !mutable {
                        self.diags.push(
                            Diagnostic::error(
                                "E0203",
                                "immutable-assign",
                                expr.span,
                                format!(
                                    "cannot call mutating method `.{}()` on immutable variable `{}`",
                                    method, name
                                ),
                            )
                            .with_hint(format!("declare `{}` with `let mut {} = ...`", name, name)),
                        );
                    }
                }
            }
            ExprKind::Field { base, .. } => {
                self.verify_mutable_receiver(base, method);
            }
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        "E0203",
                        "immutable-assign",
                        expr.span,
                        format!("`.{}()` requires a mutable variable receiver (`let mut`)", method),
                    ),
                );
            }
        }
    }

    // -------------------------------------------------------------------------
    // Expressions
    // -------------------------------------------------------------------------

    fn check_expr(&mut self, expr: &Expr, expected: Option<&Type>) -> Type {
        self.check_expr_with_outcome(expr, expected, false).0
    }

    fn check_expr_with_outcome(
        &mut self,
        expr: &Expr,
        expected: Option<&Type>,
        in_error_handler: bool,
    ) -> (Type, StmtOutcome) {
        let mut outcome = StmtOutcome { diverges: false };
        let ty = match &expr.kind {
            ExprKind::Int(_) => Type::Int,
            ExprKind::Float(_) => Type::Float,
            ExprKind::Bool(_) => Type::Bool,
            ExprKind::Str(_) => Type::Str,
            ExprKind::Unit => Type::Unit,

            ExprKind::Ident(name) => {
                if let Some((ty, _)) = self.lookup_var(name) {
                    ty
                } else if name == "None" {
                    if let Some(Type::Option(inner)) = expected {
                        Type::Option(inner.clone())
                    } else {
                        Type::Option(Box::new(Type::Unknown))
                    }
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            "E0102",
                            "undefined-variable",
                            expr.span,
                            format!("undefined variable `{}`", name),
                        ),
                    );
                    Type::Unknown
                }
            }

            ExprKind::List(elems) => {
                let expected_inner = match expected {
                    Some(Type::List(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                if elems.is_empty() {
                    if let Some(inner) = expected_inner {
                        Type::List(Box::new(inner.clone()))
                    } else {
                        Type::List(Box::new(Type::Unknown))
                    }
                } else {
                    let first_ty = self.check_expr(&elems[0], expected_inner);
                    let elem_target = if let Some(inner) = expected_inner {
                        self.expect_type(
                            &first_ty,
                            inner,
                            elems[0].span,
                            "list element type mismatch",
                        );
                        inner.clone()
                    } else {
                        first_ty
                    };
                    for elem in &elems[1..] {
                        let ety = self.check_expr(elem, Some(&elem_target));
                        self.expect_type(
                            &ety,
                            &elem_target,
                            elem.span,
                            "all elements in a list must have the same type",
                        );
                    }
                    Type::List(Box::new(elem_target))
                }
            }

            ExprKind::StructLit { name, fields } => {
                if let Some(info) = self.checked.structs.get(name).cloned() {
                    let mut provided = HashMap::new();
                    for (fname, fexpr) in fields {
                        if provided.contains_key(fname) {
                            self.diags.push(Diagnostic::error(
                                "E0101",
                                "duplicate-field",
                                fexpr.span,
                                format!("duplicate field `{}` in `{}` literal", fname, name),
                            ));
                            self.check_expr(fexpr, None);
                            continue;
                        }
                        if let Some((_, decl_ty)) = info.fields.iter().find(|(n, _)| n == fname) {
                            let val_ty = self.check_expr(fexpr, Some(decl_ty));
                            self.expect_type(
                                &val_ty,
                                decl_ty,
                                fexpr.span,
                                &format!("field `{}.{}` type mismatch", name, fname),
                            );
                            provided.insert(fname.clone(), ());
                        } else {
                            self.check_expr(fexpr, None);
                            self.diags.push(Diagnostic::error(
                                "E0102",
                                "unknown-field",
                                fexpr.span,
                                format!("struct `{}` has no field `{}`", name, fname),
                            ));
                        }
                    }
                    let missing: Vec<&str> = info
                        .fields
                        .iter()
                        .filter(|(n, _)| !provided.contains_key(n))
                        .map(|(n, _)| n.as_str())
                        .collect();
                    if !missing.is_empty() {
                        self.diags.push(
                            Diagnostic::error(
                                "E0204",
                                "missing-struct-fields",
                                expr.span,
                                format!(
                                    "missing field(s) in `{}` literal: {}",
                                    name,
                                    missing.join(", ")
                                ),
                            ),
                        );
                    }
                    Type::Struct(name.clone())
                } else {
                    for (_, fexpr) in fields {
                        self.check_expr(fexpr, None);
                    }
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "undefined-type",
                        expr.span,
                        format!("unknown struct `{}`", name),
                    ));
                    Type::Unknown
                }
            }

            ExprKind::Field { base, name } => self.check_field_expr(base, name, expr.span, expected),

            ExprKind::Index { base, index } => {
                let base_ty = self.check_expr(base, None);
                let idx_ty = self.check_expr(index, Some(&Type::Int));
                self.expect_type(&idx_ty, &Type::Int, index.span, "list index must have type `Int`");
                match base_ty {
                    Type::List(inner) => Type::Option(inner),
                    Type::Unknown => Type::Option(Box::new(Type::Unknown)),
                    other => {
                        self.diags.push(Diagnostic::error(
                            "E0204",
                            "type-mismatch",
                            expr.span,
                            format!("cannot index into type `{}`", other.display_name()),
                        ));
                        Type::Unknown
                    }
                }
            }

            ExprKind::Call { callee, args } => {
                self.check_call_expr(callee, args, expr.span, expected, in_error_handler)
            }

            ExprKind::Unary { op, expr: inner } => match op {
                UnaryOp::Neg => {
                    let inner_ty = self.check_expr(inner, expected);
                    match inner_ty {
                        Type::Int | Type::Float | Type::Unknown => inner_ty,
                        other => {
                            self.diags.push(
                                Diagnostic::error(
                                    "E0204",
                                    "type-mismatch",
                                    expr.span,
                                    format!("cannot apply unary `-` to `{}`", other.display_name()),
                                )
                                .with_hint(if matches!(other, Type::Distinct(_)) {
                                    "unwrap distinct type with `.value` before negation"
                                } else {
                                    "unary `-` requires `Int` or `Float`"
                                }),
                            );
                            Type::Unknown
                        }
                    }
                }
                UnaryOp::Not => {
                    let inner_ty = self.check_expr(inner, Some(&Type::Bool));
                    self.expect_type(
                        &inner_ty,
                        &Type::Bool,
                        inner.span,
                        "logical `not` requires `Bool`",
                    );
                    Type::Bool
                }
            },

            ExprKind::Binary { op, left, right } => {
                self.check_binary_expr(*op, left, right, expr.span)
            }

            ExprKind::Try(inner) => {
                let (inner_ty, err_ty) = self.check_fallible_operand(inner, expected, "`?`");
                if let Some(e) = err_ty {
                    self.record_node_error(expr.span, &e);
                    if self.checked.node_errors.get(&Self::span_key(inner.span)).is_none() {
                        self.record_node_error(inner.span, &e);
                    }
                    match self.fn_err_type.clone() {
                        None => {
                            let hint = if self.in_test {
                                "tests cannot propagate errors with `?`; use `match` or `catch`"
                                    .to_string()
                            } else if self.in_contract {
                                "contracts must be pure and cannot use `?`".to_string()
                            } else {
                                format!(
                                    "add `! {}` to the enclosing function signature or handle with `catch`",
                                    e.display_name()
                                )
                            };
                            self.diags.push(
                                Diagnostic::error(
                                    "E0402",
                                    "error-propagation",
                                    expr.span,
                                    "`?` cannot be used in a function without `! ErrorType`",
                                )
                                .with_hint(hint),
                            );
                        }
                        Some(expected_err) => {
                            if !self.types_compatible(&e, &expected_err) {
                                self.diags.push(Diagnostic::error(
                                    "E0402",
                                    "error-propagation",
                                    expr.span,
                                    format!(
                                        "`?` error type `{}` does not match enclosing function error type `{}`",
                                        e.display_name(),
                                        expected_err.display_name()
                                    ),
                                ));
                            }
                        }
                    }
                }
                inner_ty
            }

            ExprKind::Catch {
                expr: inner,
                err_var,
                handler,
            } => {
                let (ok_ty, err_ty) = self.check_fallible_operand(inner, expected, "`catch`");
                let err_bind_ty = err_ty.unwrap_or(Type::Unknown);
                if self.checked.node_errors.get(&Self::span_key(inner.span)).is_none() {
                    self.record_node_error(inner.span, &err_bind_ty);
                }
                self.record_node_error(expr.span, &err_bind_ty);
                self.push_scope();
                self.bind_var(err_var, err_bind_ty, false, handler.span);
                let handler_expected = if ok_ty != Type::Unknown {
                    Some(ok_ty.clone())
                } else {
                    expected.cloned()
                };
                let (h_ty, h_out) = self.check_block_inner(handler, handler_expected.as_ref(), false);
                self.pop_scope();
                if !h_out.diverges {
                    self.expect_type(
                        &h_ty,
                        &ok_ty,
                        handler.span,
                        "`catch` handler type must match fallible expression type",
                    );
                }
                if ok_ty != Type::Unknown {
                    ok_ty
                } else {
                    h_ty
                }
            }

            ExprKind::NullCoalesce { expr: inner, fallback } => {
                let ok_ty = self.check_null_coalesce_operand(inner, expected);
                let fb_expected = if ok_ty != Type::Unknown {
                    Some(ok_ty.clone())
                } else {
                    expected.cloned()
                };
                let fb_ty = self.check_expr(fallback, fb_expected.as_ref());
                self.expect_type(
                    &fb_ty,
                    &ok_ty,
                    fallback.span,
                    "`??` fallback type must match unwrapped value type",
                );
                if ok_ty != Type::Unknown {
                    ok_ty
                } else {
                    fb_ty
                }
            }

            ExprKind::If {
                cond,
                then_block,
                else_block,
            } => {
                let cond_ty = self.check_expr(cond, Some(&Type::Bool));
                self.expect_type(&cond_ty, &Type::Bool, cond.span, "`if` condition must be `Bool`");
                match else_block {
                    Some(eb) => {
                        let (t_ty, t_out) = self.check_block(then_block, expected);
                        let e_expected = if !t_out.diverges && t_ty != Type::Unknown {
                            Some(t_ty.clone())
                        } else {
                            expected.cloned()
                        };
                        let (e_ty, e_out) = self.check_block(eb, e_expected.as_ref());
                        outcome.diverges = t_out.diverges && e_out.diverges;
                        if t_out.diverges {
                            e_ty
                        } else if e_out.diverges {
                            t_ty
                        } else {
                            self.expect_type(
                                &e_ty,
                                &t_ty,
                                eb.span,
                                "`if` and `else` branches must have compatible types",
                            );
                            t_ty
                        }
                    }
                    None => {
                        let (t_ty, t_out) = self.check_block(then_block, Some(&Type::Unit));
                        if !t_out.diverges {
                            self.expect_type(
                                &t_ty,
                                &Type::Unit,
                                then_block.span,
                                "`if` without `else` must evaluate to `Unit`",
                            );
                        }
                        Type::Unit
                    }
                }
            }

            ExprKind::Match { scrutinee, arms } => {
                let (ty, div) = self.check_match_expr(scrutinee, arms, expr.span, expected);
                outcome.diverges = div;
                ty
            }

            ExprKind::With { overrides, body } => {
                let mut added_caps = Vec::new();
                for ov in overrides {
                    if let Some(cap) = self.check_cap_override(ov) {
                        added_caps.push(cap);
                    }
                }
                let saved_caps = self.allowed_caps.clone();
                for cap in added_caps {
                    self.allowed_caps.insert(cap);
                }
                let (body_ty, body_out) = self.check_block(body, expected);
                self.allowed_caps = saved_caps;
                outcome.diverges = body_out.diverges;
                body_ty
            }

            ExprKind::Block(block) => {
                let (ty, b_out) = self.check_block(block, expected);
                outcome.diverges = b_out.diverges;
                ty
            }
        };

        self.record_node_type(expr.span, &ty);
        (ty, outcome)
    }

    fn check_fallible_operand(
        &mut self,
        inner: &Expr,
        expected: Option<&Type>,
        op_name: &str,
    ) -> (Type, Option<Type>) {
        // Check inner with in_error_handler = true so a naked fallible call doesn't emit E0403.
        let expected_res = expected.map(|t| Type::Result(Box::new(t.clone()), Box::new(Type::Unknown)));
        let (ty, _) = self.check_expr_with_outcome(inner, expected_res.as_ref(), true);

        if let Some(call_err) = self.checked.node_errors.get(&Self::span_key(inner.span)).cloned() {
            // Fallible function call!
            return (ty, Some(call_err));
        }

        match ty {
            Type::Result(ok, err) => (*ok, Some(*err)),
            Type::Option(inner_t) => {
                self.diags.push(
                    Diagnostic::error(
                        "E0204",
                        "type-mismatch",
                        inner.span,
                        format!(
                            "{} requires a fallible call or `Result[T, E]`, found `Option[{}]`",
                            op_name,
                            inner_t.display_name()
                        ),
                    )
                    .with_hint("use `match` or `??` / `.unwrap_or(...)` for `Option`"),
                );
                (*inner_t, None)
            }
            Type::Unknown => (Type::Unknown, None),
            other => {
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "type-mismatch",
                    inner.span,
                    format!(
                        "{} requires a fallible call or `Result[T, E]`, found `{}`",
                        op_name,
                        other.display_name()
                    ),
                ));
                (Type::Unknown, None)
            }
        }
    }

    fn check_null_coalesce_operand(&mut self, inner: &Expr, expected: Option<&Type>) -> Type {
        let (ty, _) = self.check_expr_with_outcome(inner, None, true);
        if self.checked.node_errors.contains_key(&Self::span_key(inner.span)) {
            return ty;
        }
        match ty {
            Type::Option(t) => *t,
            Type::Result(ok, _) => *ok,
            Type::Unknown => expected.cloned().unwrap_or(Type::Unknown),
            other => {
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "type-mismatch",
                    inner.span,
                    format!(
                        "`??` requires `Option[T]`, `Result[T, E]`, or a fallible call, found `{}`",
                        other.display_name()
                    ),
                ));
                Type::Unknown
            }
        }
    }

    fn check_field_expr(
        &mut self,
        base: &Expr,
        name: &str,
        span: Span,
        expected: Option<&Type>,
    ) -> Type {
        if let ExprKind::Ident(ident) = &base.kind {
            if !self.is_var_in_scope(ident) {
                if ident == "Option" && name == "None" {
                    self.record_node_type(base.span, &Type::Unit);
                    return match expected {
                        Some(Type::Option(inner)) => Type::Option(inner.clone()),
                        _ => Type::Option(Box::new(Type::Unknown)),
                    };
                }
                if let Some(info) = self.checked.enums.get(ident).cloned() {
                    self.record_node_type(base.span, &Type::Enum(ident.clone()));
                    return self.check_unit_variant(&info, ident, name, span, Type::Enum(ident.clone()));
                }
                if let Some(info) = self.checked.errors.get(ident).cloned() {
                    self.record_node_type(base.span, &Type::Error(ident.clone()));
                    return self.check_unit_variant(&info, ident, name, span, Type::Error(ident.clone()));
                }
            }
        }

        let base_ty = self.check_expr(base, None);
        match &base_ty {
            Type::Struct(sname) => {
                if let Some(info) = self.checked.structs.get(sname) {
                    if let Some((_, fty)) = info.fields.iter().find(|(n, _)| n == name) {
                        fty.clone()
                    } else {
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-field",
                            span,
                            format!("struct `{}` has no field `{}`", sname, name),
                        ));
                        Type::Unknown
                    }
                } else {
                    Type::Unknown
                }
            }
            Type::Distinct(dname) => {
                if name == "value" {
                    if let Some(info) = self.checked.type_aliases.get(dname) {
                        info.base.clone()
                    } else {
                        Type::Unknown
                    }
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            "E0204",
                            "unknown-field",
                            span,
                            format!(
                                "distinct type `{}` has no field `{}` (use `.value` to unwrap)",
                                dname, name
                            ),
                        ),
                    );
                    Type::Unknown
                }
            }
            Type::Unknown => Type::Unknown,
            other => {
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "unknown-field",
                    span,
                    format!("type `{}` has no field `{}`", other.display_name(), name),
                ));
                Type::Unknown
            }
        }
    }

    fn check_unit_variant(
        &mut self,
        info: &EnumInfo,
        type_name: &str,
        variant_name: &str,
        span: Span,
        ret_ty: Type,
    ) -> Type {
        if let Some(v) = info.variants.iter().find(|v| v.name == variant_name) {
            if !v.fields.is_empty() {
                self.diags.push(
                    Diagnostic::error(
                        "E0204",
                        "variant-arity-mismatch",
                        span,
                        format!(
                            "variant `{}.{}` expects {} argument(s)",
                            type_name,
                            variant_name,
                            v.fields.len()
                        ),
                    ),
                );
            }
            ret_ty
        } else {
            self.diags.push(Diagnostic::error(
                "E0102",
                "unknown-variant",
                span,
                format!("`{}` has no variant `{}`", type_name, variant_name),
            ));
            Type::Unknown
        }
    }

    // -------------------------------------------------------------------------
    // Calls, Built-ins, Methods & Refinements
    // -------------------------------------------------------------------------

    fn check_call_expr(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        call_span: Span,
        expected: Option<&Type>,
        in_error_handler: bool,
    ) -> Type {
        match &callee.kind {
            ExprKind::Ident(name) => {
                let ret_ty = match name.as_str() {
                    "assert" => {
                        if self.expect_arg_count("assert", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Bool));
                            self.expect_type(
                                &ty,
                                &Type::Bool,
                                args[0].span,
                                "`assert` requires a `Bool` argument",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Type::Unit
                    }
                    "assert_eq" => {
                        if self.expect_arg_count("assert_eq", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], None);
                            let t1 = self.check_expr(&args[1], Some(&t0));
                            self.expect_type(
                                &t1,
                                &t0,
                                args[1].span,
                                "`assert_eq` arguments must have identical types",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Type::Unit
                    }
                    "Some" => {
                        let inner_exp = match expected {
                            Some(Type::Option(inner)) => Some(inner.as_ref()),
                            _ => None,
                        };
                        if self.expect_arg_count("Some", 1, args.len(), call_span) {
                            let t = self.check_expr(&args[0], inner_exp);
                            if let Some(exp) = inner_exp {
                                self.expect_type(&t, exp, args[0].span, "`Some` payload type mismatch");
                                Type::Option(Box::new(exp.clone()))
                            } else {
                                Type::Option(Box::new(t))
                            }
                        } else {
                            self.check_args_fallback(args);
                            Type::Option(Box::new(Type::Unknown))
                        }
                    }
                    "Ok" => self.check_result_ctor("Ok", true, args, call_span, expected),
                    "Err" => self.check_result_ctor("Err", false, args, call_span, expected),
                    _ if self.checked.type_aliases.contains_key(name) => {
                        self.check_refined_constructor(name, args, call_span)
                    }
                    _ if self.checked.functions.contains_key(name) => {
                        let sig = self.checked.functions.get(name).unwrap().clone();
                        self.check_user_fn_call(&sig, args, call_span, in_error_handler)
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "undefined-function",
                            callee.span,
                            format!("undefined function `{}`", name),
                        ));
                        Type::Unknown
                    }
                };
                self.record_node_type(callee.span, &ret_ty);
                ret_ty
            }

            ExprKind::Field { base, name: method } => {
                // Static namespace / type / enum / error calls when `base` is not a local variable
                if let ExprKind::Ident(ns) = &base.kind {
                    if !self.is_var_in_scope(ns) {
                        if let Some(ty) = self.try_check_static_call(ns, base.span, method, args, call_span, expected) {
                            self.record_node_type(callee.span, &ty);
                            return ty;
                        }
                    }
                }

                // Value method call
                let base_ty = self.check_expr(base, None);
                let ret_ty = self.check_method_call(base, &base_ty, method, args, call_span);
                self.record_node_type(callee.span, &ret_ty);
                ret_ty
            }

            _ => {
                self.check_expr(callee, None);
                self.check_args_fallback(args);
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "not-callable",
                    callee.span,
                    "expression is not callable",
                ));
                Type::Unknown
            }
        }
    }

    fn check_result_ctor(
        &mut self,
        label: &str,
        is_ok: bool,
        args: &[Expr],
        call_span: Span,
        expected: Option<&Type>,
    ) -> Type {
        let (ok_exp, err_exp) = match expected {
            Some(Type::Result(ok, err)) => (Some(ok.as_ref()), Some(err.as_ref())),
            _ => (None, None),
        };
        if !self.expect_arg_count(label, 1, args.len(), call_span) {
            self.check_args_fallback(args);
            return Type::Result(Box::new(Type::Unknown), Box::new(Type::Unknown));
        }
        if is_ok {
            let t = self.check_expr(&args[0], ok_exp);
            let ok_t = if let Some(exp) = ok_exp {
                self.expect_type(&t, exp, args[0].span, "`Ok` payload type mismatch");
                exp.clone()
            } else {
                t
            };
            let err_t = err_exp.cloned().unwrap_or(Type::Unknown);
            Type::Result(Box::new(ok_t), Box::new(err_t))
        } else {
            let t = self.check_expr(&args[0], err_exp);
            let err_t = if let Some(exp) = err_exp {
                self.expect_type(&t, exp, args[0].span, "`Err` payload type mismatch");
                exp.clone()
            } else {
                t
            };
            let ok_t = ok_exp.cloned().unwrap_or(Type::Unknown);
            Type::Result(Box::new(ok_t), Box::new(err_t))
        }
    }

    fn check_user_fn_call(
        &mut self,
        sig: &FnSig,
        args: &[Expr],
        call_span: Span,
        in_error_handler: bool,
    ) -> Type {
        if self.expect_arg_count(&sig.name, sig.params.len(), args.len(), call_span) {
            for (arg, (pname, pty)) in args.iter().zip(sig.params.iter()) {
                let arg_ty = self.check_expr(arg, Some(pty));
                self.expect_type(
                    &arg_ty,
                    pty,
                    arg.span,
                    &format!("argument `{}` to `{}` has wrong type", pname, sig.name),
                );
            }
        } else {
            self.check_args_fallback(args);
        }

        for cap in &sig.uses {
            self.require_capability(
                cap,
                call_span,
                &format!("calling `{}` requires capability `{}`", sig.name, cap),
            );
        }

        if let Some(err_ty) = &sig.err {
            self.record_node_error(call_span, err_ty);
            if !in_error_handler {
                self.diags.push(
                    Diagnostic::error(
                        "E0403",
                        "unhandled-fallible-call",
                        call_span,
                        format!(
                            "unhandled fallible call to `{}` (can fail with `{}`)",
                            sig.name,
                            err_ty.display_name()
                        ),
                    )
                    .with_hint("use `?` to propagate, `catch e { ... }` to handle, or `?? fallback`"),
                );
            }
        }

        sig.ret.clone()
    }

    fn try_check_static_call(
        &mut self,
        ns: &str,
        ns_span: Span,
        method: &str,
        args: &[Expr],
        call_span: Span,
        expected: Option<&Type>,
    ) -> Option<Type> {
        match ns {
            "Io" => {
                self.record_node_type(ns_span, &Type::Unit);
                match method {
                    "println" | "print" | "eprintln" => {
                        self.require_capability(
                            "Io",
                            call_span,
                            &format!("`Io.{}` requires capability `Io`", method),
                        );
                        if self.expect_arg_count(&format!("Io.{}", method), 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                &format!("`Io.{}` expects `Str`", method),
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Unit)
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Io` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Clock" => {
                self.record_node_type(ns_span, &Type::Unit);
                if method == "now_ms" {
                    self.require_capability(
                        "Clock",
                        call_span,
                        "`Clock.now_ms` requires capability `Clock`",
                    );
                    if !self.expect_arg_count("Clock.now_ms", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Some(Type::Int)
                } else {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`Clock` has no method `{}`", method),
                    ));
                    Some(Type::Unknown)
                }
            }

            "Env" => {
                self.record_node_type(ns_span, &Type::Unit);
                match method {
                    "get" => {
                        self.require_capability("Env", call_span, "`Env.get` requires capability `Env`");
                        if self.expect_arg_count("Env.get", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&ty, &Type::Str, args[0].span, "`Env.get` expects `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Option(Box::new(Type::Str)))
                    }
                    "args" => {
                        self.require_capability("Env", call_span, "`Env.args` requires capability `Env`");
                        if !self.expect_arg_count("Env.args", 0, args.len(), call_span) {
                            self.check_args_fallback(args);
                        }
                        Some(Type::List(Box::new(Type::Str)))
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Env` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Fs" => {
                self.record_node_type(ns_span, &Type::Unit);
                match method {
                    "read_to_str" => {
                        self.require_capability("Fs", call_span, "`Fs.read_to_str` requires capability `Fs`");
                        if self.expect_arg_count("Fs.read_to_str", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&ty, &Type::Str, args[0].span, "`Fs.read_to_str` expects path `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::Str), Box::new(Type::Str)))
                    }
                    "write_str" => {
                        self.require_capability("Fs", call_span, "`Fs.write_str` requires capability `Fs`");
                        if self.expect_arg_count("Fs.write_str", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&t0, &Type::Str, args[0].span, "`Fs.write_str` expects path `Str`");
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(&t1, &Type::Str, args[1].span, "`Fs.write_str` expects content `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::Unit), Box::new(Type::Str)))
                    }
                    "exists" => {
                        self.require_capability("Fs", call_span, "`Fs.exists` requires capability `Fs`");
                        if self.expect_arg_count("Fs.exists", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&ty, &Type::Str, args[0].span, "`Fs.exists` expects path `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Bool)
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Fs` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Rand" => {
                self.record_node_type(ns_span, &Type::Unit);
                if method == "int" {
                    self.require_capability("Rand", call_span, "`Rand.int` requires capability `Rand`");
                    if self.expect_arg_count("Rand.int", 2, args.len(), call_span) {
                        let t0 = self.check_expr(&args[0], Some(&Type::Int));
                        self.expect_type(&t0, &Type::Int, args[0].span, "`Rand.int` min must be `Int`");
                        let t1 = self.check_expr(&args[1], Some(&Type::Int));
                        self.expect_type(&t1, &Type::Int, args[1].span, "`Rand.int` max must be `Int`");
                    } else {
                        self.check_args_fallback(args);
                    }
                    Some(Type::Int)
                } else {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`Rand` has no method `{}`", method),
                    ));
                    Some(Type::Unknown)
                }
            }

            "Int" => {
                self.record_node_type(ns_span, &Type::Int);
                match method {
                    "to_str" => {
                        if self.expect_arg_count("Int.to_str", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Int));
                            self.expect_type(&ty, &Type::Int, args[0].span, "`Int.to_str` expects `Int`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Str)
                    }
                    "abs" => {
                        if self.expect_arg_count("Int.abs", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Int));
                            self.expect_type(&ty, &Type::Int, args[0].span, "`Int.abs` expects `Int`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Int)
                    }
                    "div" => {
                        if self.expect_arg_count("Int.div", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Int));
                            self.expect_type(&t0, &Type::Int, args[0].span, "`Int.div` dividend must be `Int`");
                            let t1 = self.check_expr(&args[1], Some(&Type::Int));
                            self.expect_type(&t1, &Type::Int, args[1].span, "`Int.div` divisor must be `Int`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Option(Box::new(Type::Int)))
                    }
                    "parse" => {
                        if self.expect_arg_count("Int.parse", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&ty, &Type::Str, args[0].span, "`Int.parse` expects `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::Int), Box::new(Type::Str)))
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Int` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Float" => {
                self.record_node_type(ns_span, &Type::Float);
                match method {
                    "from_int" => {
                        if self.expect_arg_count("Float.from_int", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Int));
                            self.expect_type(
                                &ty,
                                &Type::Int,
                                args[0].span,
                                "`Float.from_int` expects `Int`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Float)
                    }
                    "to_str" => {
                        if self.expect_arg_count("Float.to_str", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Float));
                            self.expect_type(
                                &ty,
                                &Type::Float,
                                args[0].span,
                                "`Float.to_str` expects `Float`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Str)
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Float` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Bool" => {
                self.record_node_type(ns_span, &Type::Bool);
                if method == "to_str" {
                    if self.expect_arg_count("Bool.to_str", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Bool));
                        self.expect_type(&ty, &Type::Bool, args[0].span, "`Bool.to_str` expects `Bool`");
                    } else {
                        self.check_args_fallback(args);
                    }
                    Some(Type::Str)
                } else {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`Bool` has no method `{}`", method),
                    ));
                    Some(Type::Unknown)
                }
            }

            "Str" => {
                self.record_node_type(ns_span, &Type::Str);
                match method {
                    "len" => {
                        if self.expect_arg_count("Str.len", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&ty, &Type::Str, args[0].span, "`Str.len` expects `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Int)
                    }
                    "contains" => {
                        if self.expect_arg_count("Str.contains", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&t0, &Type::Str, args[0].span, "`Str.contains` expects `Str`");
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(&t1, &Type::Str, args[1].span, "`Str.contains` expects `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Bool)
                    }
                    "trim" => {
                        if self.expect_arg_count("Str.trim", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&ty, &Type::Str, args[0].span, "`Str.trim` expects `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Str)
                    }
                    "concat" => {
                        if self.expect_arg_count("Str.concat", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&t0, &Type::Str, args[0].span, "`Str.concat` expects `Str`");
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(&t1, &Type::Str, args[1].span, "`Str.concat` expects `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Str)
                    }
                    "lines" => {
                        if self.expect_arg_count("Str.lines", 1, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&t0, &Type::Str, args[0].span, "`Str.lines` expects `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::List(Box::new(Type::Str)))
                    }
                    "split" => {
                        if self.expect_arg_count("Str.split", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&t0, &Type::Str, args[0].span, "`Str.split` expects `Str`");
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(&t1, &Type::Str, args[1].span, "`Str.split` expects `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::List(Box::new(Type::Str)))
                    }
                    "starts_with" => {
                        if self.expect_arg_count("Str.starts_with", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&t0, &Type::Str, args[0].span, "`Str.starts_with` expects `Str`");
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(&t1, &Type::Str, args[1].span, "`Str.starts_with` expects `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Bool)
                    }
                    "replace" => {
                        if self.expect_arg_count("Str.replace", 3, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(&t0, &Type::Str, args[0].span, "`Str.replace` expects `Str`");
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(&t1, &Type::Str, args[1].span, "`Str.replace` expects `Str`");
                            let t2 = self.check_expr(&args[2], Some(&Type::Str));
                            self.expect_type(&t2, &Type::Str, args[2].span, "`Str.replace` expects `Str`");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Str)
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Str` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Option" => {
                self.record_node_type(ns_span, &Type::Unit);
                match method {
                    "Some" => {
                        let inner_exp = match expected {
                            Some(Type::Option(inner)) => Some(inner.as_ref()),
                            _ => None,
                        };
                        if self.expect_arg_count("Option.Some", 1, args.len(), call_span) {
                            let t = self.check_expr(&args[0], inner_exp);
                            if let Some(exp) = inner_exp {
                                self.expect_type(&t, exp, args[0].span, "`Option.Some` payload mismatch");
                                Some(Type::Option(Box::new(exp.clone())))
                            } else {
                                Some(Type::Option(Box::new(t)))
                            }
                        } else {
                            self.check_args_fallback(args);
                            Some(Type::Option(Box::new(Type::Unknown)))
                        }
                    }
                    "is_some" | "is_none" => {
                        if self.expect_arg_count(&format!("Option.{}", method), 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], None);
                            if !matches!(ty, Type::Option(_) | Type::Unknown) {
                                self.diags.push(Diagnostic::error(
                                    "E0204",
                                    "type-mismatch",
                                    args[0].span,
                                    format!("`Option.{}` expects `Option[T]`, found `{}`", method, ty.display_name()),
                                ));
                            }
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Bool)
                    }
                    "unwrap_or" => {
                        if self.expect_arg_count("Option.unwrap_or", 2, args.len(), call_span) {
                            let opt_ty = self.check_expr(&args[0], None);
                            match opt_ty {
                                Type::Option(inner) => {
                                    let def_ty = self.check_expr(&args[1], Some(&inner));
                                    self.expect_type(
                                        &def_ty,
                                        &inner,
                                        args[1].span,
                                        "`Option.unwrap_or` default value type mismatch",
                                    );
                                    Some(*inner)
                                }
                                Type::Unknown => {
                                    self.check_expr(&args[1], None);
                                    Some(Type::Unknown)
                                }
                                other => {
                                    self.check_expr(&args[1], None);
                                    self.diags.push(Diagnostic::error(
                                        "E0204",
                                        "type-mismatch",
                                        args[0].span,
                                        format!("`Option.unwrap_or` expects `Option[T]`, found `{}`", other.display_name()),
                                    ));
                                    Some(Type::Unknown)
                                }
                            }
                        } else {
                            self.check_args_fallback(args);
                            Some(Type::Unknown)
                        }
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Option` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Result" => {
                self.record_node_type(ns_span, &Type::Unit);
                match method {
                    "Ok" => Some(self.check_result_ctor("Result.Ok", true, args, call_span, expected)),
                    "Err" => Some(self.check_result_ctor("Result.Err", false, args, call_span, expected)),
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Result` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            _ if self.checked.type_aliases.contains_key(ns) => {
                let target_ty = {
                    let info = self.checked.type_aliases.get(ns).unwrap();
                    if info.distinct {
                        Type::Distinct(ns.to_string())
                    } else {
                        info.base.clone()
                    }
                };
                self.record_node_type(ns_span, &target_ty);
                if method == "parse" {
                    let base_ty = self.checked.type_aliases.get(ns).unwrap().base.clone();
                    if self.expect_arg_count(&format!("{}.parse", ns), 1, args.len(), call_span) {
                        let arg_ty = self.check_expr(&args[0], Some(&base_ty));
                        self.expect_type(
                            &arg_ty,
                            &base_ty,
                            args[0].span,
                            &format!("`{}.parse` expects `{}`", ns, base_ty.display_name()),
                        );
                    } else {
                        self.check_args_fallback(args);
                    }
                    Some(Type::Result(Box::new(target_ty), Box::new(Type::Str)))
                } else {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("type `{}` has no method `{}` (did you mean `.parse(...)`?)", ns, method),
                    ));
                    Some(Type::Unknown)
                }
            }

            _ if self.checked.enums.contains_key(ns) => {
                let info = self.checked.enums.get(ns).unwrap().clone();
                let ty = Type::Enum(ns.to_string());
                self.record_node_type(ns_span, &ty);
                Some(self.check_variant_call(&info, ns, method, args, call_span, ty))
            }

            _ if self.checked.errors.contains_key(ns) => {
                let info = self.checked.errors.get(ns).unwrap().clone();
                let ty = Type::Error(ns.to_string());
                self.record_node_type(ns_span, &ty);
                Some(self.check_variant_call(&info, ns, method, args, call_span, ty))
            }

            _ => None,
        }
    }

    fn check_variant_call(
        &mut self,
        info: &EnumInfo,
        type_name: &str,
        variant_name: &str,
        args: &[Expr],
        call_span: Span,
        ret_ty: Type,
    ) -> Type {
        if let Some(v) = info.variants.iter().find(|v| v.name == variant_name) {
            if self.expect_arg_count(
                &format!("{}.{}", type_name, variant_name),
                v.fields.len(),
                args.len(),
                call_span,
            ) {
                for (arg, (fname, fty)) in args.iter().zip(v.fields.iter()) {
                    let arg_ty = self.check_expr(arg, Some(fty));
                    self.expect_type(
                        &arg_ty,
                        fty,
                        arg.span,
                        &format!(
                            "field `{}` of variant `{}.{}` type mismatch",
                            fname, type_name, variant_name
                        ),
                    );
                }
            } else {
                self.check_args_fallback(args);
            }
            ret_ty
        } else {
            self.check_args_fallback(args);
            self.diags.push(Diagnostic::error(
                "E0102",
                "unknown-variant",
                call_span,
                format!("`{}` has no variant `{}`", type_name, variant_name),
            ));
            Type::Unknown
        }
    }

    fn check_method_call(
        &mut self,
        base: &Expr,
        base_ty: &Type,
        method: &str,
        args: &[Expr],
        call_span: Span,
    ) -> Type {
        match base_ty {
            Type::Str => match method {
                "len" => {
                    if !self.expect_arg_count("Str.len", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Int
                }
                "contains" => {
                    if self.expect_arg_count("Str.contains", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Str));
                        self.expect_type(&ty, &Type::Str, args[0].span, "`contains` expects `Str`");
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Bool
                }
                "trim" => {
                    if !self.expect_arg_count("Str.trim", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                "concat" => {
                    if self.expect_arg_count("Str.concat", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Str));
                        self.expect_type(&ty, &Type::Str, args[0].span, "`concat` expects `Str`");
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                "lines" => {
                    if !self.expect_arg_count("Str.lines", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::List(Box::new(Type::Str))
                }
                "split" => {
                    if self.expect_arg_count("Str.split", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Str));
                        self.expect_type(&ty, &Type::Str, args[0].span, "`split` expects `Str`");
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::List(Box::new(Type::Str))
                }
                "starts_with" => {
                    if self.expect_arg_count("Str.starts_with", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Str));
                        self.expect_type(&ty, &Type::Str, args[0].span, "`starts_with` expects `Str`");
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Bool
                }
                "replace" => {
                    if self.expect_arg_count("Str.replace", 2, args.len(), call_span) {
                        let t0 = self.check_expr(&args[0], Some(&Type::Str));
                        self.expect_type(&t0, &Type::Str, args[0].span, "`replace` expects `Str`");
                        let t1 = self.check_expr(&args[1], Some(&Type::Str));
                        self.expect_type(&t1, &Type::Str, args[1].span, "`replace` expects `Str`");
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                _ => {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`Str` has no method `{}`", method),
                    ));
                    Type::Unknown
                }
            },

            Type::List(inner) => match method {
                "len" => {
                    if !self.expect_arg_count("List.len", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Int
                }
                "get" => {
                    if self.expect_arg_count("List.get", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Int));
                        self.expect_type(&ty, &Type::Int, args[0].span, "`List.get` index must be `Int`");
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Option(inner.clone())
                }
                "push" => {
                    self.verify_mutable_receiver(base, "push");
                    if self.expect_arg_count("List.push", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(inner));
                        self.expect_type(
                            &ty,
                            inner,
                            args[0].span,
                            "`List.push` element type mismatch",
                        );
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Unit
                }
                _ => {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`List` has no method `{}`", method),
                    ));
                    Type::Unknown
                }
            },

            Type::Option(inner) => match method {
                "is_some" | "is_none" => {
                    if !self.expect_arg_count(&format!("Option.{}", method), 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Bool
                }
                "unwrap_or" => {
                    if self.expect_arg_count("Option.unwrap_or", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(inner));
                        self.expect_type(
                            &ty,
                            inner,
                            args[0].span,
                            "`Option.unwrap_or` default value type mismatch",
                        );
                    } else {
                        self.check_args_fallback(args);
                    }
                    inner.as_ref().clone()
                }
                _ => {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`Option` has no method `{}`", method),
                    ));
                    Type::Unknown
                }
            },

            Type::Int => match method {
                "to_str" => {
                    if !self.expect_arg_count("Int.to_str", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                "abs" => {
                    if !self.expect_arg_count("Int.abs", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Int
                }
                _ => {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`Int` has no method `{}`", method),
                    ));
                    Type::Unknown
                }
            },

            Type::Float => match method {
                "to_str" => {
                    if !self.expect_arg_count("Float.to_str", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                _ => {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`Float` has no method `{}`", method),
                    ));
                    Type::Unknown
                }
            },

            Type::Bool => match method {
                "to_str" => {
                    if !self.expect_arg_count("Bool.to_str", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                _ => {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`Bool` has no method `{}`", method),
                    ));
                    Type::Unknown
                }
            },

            Type::Unknown => {
                self.check_args_fallback(args);
                Type::Unknown
            }

            other => {
                self.check_args_fallback(args);
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "unknown-method",
                    call_span,
                    format!("type `{}` has no method `{}`", other.display_name(), method),
                ));
                Type::Unknown
            }
        }
    }

    fn check_refined_constructor(&mut self, type_name: &str, args: &[Expr], call_span: Span) -> Type {
        let info = self.checked.type_aliases.get(type_name).unwrap().clone();
        let ret_ty = if info.distinct {
            Type::Distinct(type_name.to_string())
        } else {
            info.base.clone()
        };

        if !self.expect_arg_count(type_name, 1, args.len(), call_span) {
            self.check_args_fallback(args);
            return ret_ty;
        }

        let arg = &args[0];
        let arg_ty = self.check_expr(arg, Some(&info.base));
        if !self.types_compatible(&arg_ty, &info.base) {
            self.diags.push(Diagnostic::error(
                "E0204",
                "type-mismatch",
                arg.span,
                format!(
                    "`{}` constructor expects `{}`, found `{}`",
                    type_name,
                    info.base.display_name(),
                    arg_ty.display_name()
                ),
            ));
            return ret_ty;
        }

        if let Some(refinement) = &info.refinement {
            let root_base = self.resolve_base_including_alias(&info.base);
            if root_base == Type::Int {
                if let Some(val) = Self::eval_const_int(arg) {
                    if !Self::satisfies_int_refinement(val, refinement) {
                        self.diags.push(
                            Diagnostic::error(
                                "E0301",
                                "refinement-failed",
                                call_span,
                                format!(
                                    "compile-time refinement failed: `{}` does not satisfy `{}`",
                                    val, type_name
                                ),
                            )
                            .with_hint(Self::describe_refinement(type_name, refinement)),
                        );
                    }
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            "E0302",
                            "runtime-refinement-requires-parse",
                            call_span,
                            format!(
                                "cannot construct refined type `{}` from non-literal expression",
                                type_name
                            ),
                        )
                        .with_hint(format!(
                            "use `{}.parse(...)` to validate runtime values explicitly",
                            type_name
                        ))
                        .with_fix(format!("{}.parse(...)", type_name)),
                    );
                }
            } else if root_base == Type::Str {
                if let Some(s) = Self::eval_const_str(arg) {
                    if !Self::satisfies_str_refinement(s, refinement) {
                        self.diags.push(
                            Diagnostic::error(
                                "E0301",
                                "refinement-failed",
                                call_span,
                                format!(
                                    "compile-time refinement failed: string literal of length {} does not satisfy `{}`",
                                    s.len(),
                                    type_name
                                ),
                            )
                            .with_hint(Self::describe_refinement(type_name, refinement)),
                        );
                    }
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            "E0302",
                            "runtime-refinement-requires-parse",
                            call_span,
                            format!(
                                "cannot construct refined type `{}` from non-literal expression",
                                type_name
                            ),
                        )
                        .with_hint(format!(
                            "use `{}.parse(...)` to validate runtime values explicitly",
                            type_name
                        ))
                        .with_fix(format!("{}.parse(...)", type_name)),
                    );
                }
            } else {
                self.diags.push(
                    Diagnostic::error(
                        "E0302",
                        "runtime-refinement-requires-parse",
                        call_span,
                        format!(
                            "cannot construct refined type `{}` from non-literal expression",
                            type_name
                        ),
                    )
                    .with_hint(format!("use `{}.parse(...)` instead", type_name))
                    .with_fix(format!("{}.parse(...)", type_name)),
                );
            }
        }

        ret_ty
    }

    fn eval_const_int(expr: &Expr) -> Option<i64> {
        match &expr.kind {
            ExprKind::Int(n) => Some(*n),
            ExprKind::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => Self::eval_const_int(inner).and_then(|v| v.checked_neg()),
            _ => None,
        }
    }

    fn eval_const_float(expr: &Expr) -> Option<f64> {
        match &expr.kind {
            ExprKind::Float(f) => Some(*f),
            ExprKind::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => Self::eval_const_float(inner).map(|v| -v),
            _ => None,
        }
    }

    fn eval_const_str(expr: &Expr) -> Option<&str> {
        match &expr.kind {
            ExprKind::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn satisfies_int_refinement(val: i64, refinement: &Refinement) -> bool {
        match refinement {
            Refinement::Range {
                min,
                max,
                inclusive,
                ..
            } => {
                if *inclusive {
                    val >= *min && val <= *max
                } else {
                    val >= *min && val < *max
                }
            }
            Refinement::Predicate {
                target: RefineTarget::It,
                op,
                value,
                ..
            } => Self::eval_cmp(val, *op, *value),
            _ => false,
        }
    }

    fn satisfies_str_refinement(s: &str, refinement: &Refinement) -> bool {
        match refinement {
            Refinement::Predicate {
                target: RefineTarget::Len,
                op,
                value,
                ..
            } => Self::eval_cmp(s.len() as i64, *op, *value),
            _ => false,
        }
    }

    fn eval_cmp(lhs: i64, op: BinOp, rhs: i64) -> bool {
        match op {
            BinOp::Eq => lhs == rhs,
            BinOp::Neq => lhs != rhs,
            BinOp::Lt => lhs < rhs,
            BinOp::Lte => lhs <= rhs,
            BinOp::Gt => lhs > rhs,
            BinOp::Gte => lhs >= rhs,
            _ => false,
        }
    }

    fn describe_refinement(name: &str, r: &Refinement) -> String {
        match r {
            Refinement::Range {
                min,
                max,
                inclusive,
                ..
            } => {
                let dots = if *inclusive { "..=" } else { ".." };
                format!("`{}` requires value in `{}{}{}`", name, min, dots, max)
            }
            Refinement::Predicate {
                target, op, value, ..
            } => {
                let t = match target {
                    RefineTarget::It => "it",
                    RefineTarget::Len => "len",
                };
                let o = match op {
                    BinOp::Eq => "==",
                    BinOp::Neq => "!=",
                    BinOp::Lt => "<",
                    BinOp::Lte => "<=",
                    BinOp::Gt => ">",
                    BinOp::Gte => ">=",
                    _ => "?",
                };
                format!("`{}` requires `{} {} {}`", name, t, o, value)
            }
        }
    }

    fn is_non_zero_refined_int(&self, ty: &Type) -> bool {
        let Type::Distinct(name) = ty else {
            return false;
        };
        let Some(info) = self.checked.type_aliases.get(name) else {
            return false;
        };
        if self.resolve_base_including_alias(&info.base) != Type::Int {
            return false;
        }
        let Some(refinement) = &info.refinement else {
            return false;
        };
        match refinement {
            Refinement::Range {
                min,
                max,
                inclusive,
                ..
            } => *min > 0 || (if *inclusive { *max < 0 } else { *max <= 0 }),
            Refinement::Predicate {
                target: RefineTarget::It,
                op,
                value,
                ..
            } => match op {
                BinOp::Neq => *value == 0,
                BinOp::Gt => *value >= 0,
                BinOp::Gte => *value > 0,
                BinOp::Lt => *value <= 0,
                BinOp::Lte => *value < 0,
                BinOp::Eq => *value != 0,
                _ => false,
            },
            _ => false,
        }
    }

    // -------------------------------------------------------------------------
    // Binary Operators & Safe Division
    // -------------------------------------------------------------------------

    fn check_binary_expr(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
    ) -> Type {
        let lty = self.check_expr(left, None);
        let rty = self.check_expr(right, Some(&lty));

        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                if lty == Type::Unknown || rty == Type::Unknown {
                    return Type::Unknown;
                }
                if lty == Type::Int && rty == Type::Int {
                    return Type::Int;
                }
                if lty == Type::Float && rty == Type::Float {
                    return Type::Float;
                }
                self.emit_numeric_op_error(op, &lty, &rty, span);
                Type::Unknown
            }

            BinOp::Div | BinOp::Mod => {
                if lty == Type::Unknown || rty == Type::Unknown {
                    return Type::Unknown;
                }
                if lty == Type::Float && rty == Type::Float {
                    if op == BinOp::Mod {
                        self.diags.push(Diagnostic::error(
                            "E0204",
                            "type-mismatch",
                            span,
                            "`%` is only supported on `Int`, not `Float`",
                        ));
                        return Type::Unknown;
                    }
                    if let Some(f) = Self::eval_const_float(right) {
                        if f == 0.0 {
                            self.diags.push(Diagnostic::error(
                                "E0303",
                                "unsafe-division",
                                right.span,
                                "division by zero `0.0`",
                            ));
                        }
                    }
                    return Type::Float;
                }

                // Integer division/modulo: allow `Int op Int` OR `Int op NonZeroDistinctInt`
                let left_is_int = lty == Type::Int;
                let right_is_int = rty == Type::Int;
                let right_is_nonzero_distinct = self.is_non_zero_refined_int(&rty);

                if left_is_int && (right_is_int || right_is_nonzero_distinct) {
                    if let Some(val) = Self::eval_const_int(right) {
                        if val == 0 {
                            self.diags.push(
                                Diagnostic::error(
                                    "E0303",
                                    "unsafe-division",
                                    right.span,
                                    "division by literal `0`",
                                )
                                .with_hint("use a non-zero divisor or `Int.div(a, b)`"),
                            );
                        }
                    } else if !right_is_nonzero_distinct {
                        self.diags.push(
                            Diagnostic::error(
                                "E0303",
                                "unsafe-division",
                                span,
                                "potentially unsafe integer division/modulo by unverified `Int`",
                            )
                            .with_hint(
                                "use `Int.div(a, b) -> Option[Int]` or refine the divisor with a `NonZero` type (`distinct Int where it != 0`)",
                            ),
                        );
                    }
                    return Type::Int;
                }

                self.emit_numeric_op_error(op, &lty, &rty, span);
                Type::Unknown
            }

            BinOp::Eq | BinOp::Neq => {
                if !self.types_compatible(&lty, &rty) {
                    let mut diag = Diagnostic::error(
                        "E0204",
                        "type-mismatch",
                        span,
                        format!(
                            "cannot compare `{}` and `{}`",
                            lty.display_name(),
                            rty.display_name()
                        ),
                    );
                    if matches!(
                        (&lty, &rty),
                        (Type::Int, Type::Float) | (Type::Float, Type::Int)
                    ) {
                        diag = diag.with_hint("use `Float.from_int(...)` to compare `Int` and `Float`");
                    } else if matches!(lty, Type::Distinct(_)) || matches!(rty, Type::Distinct(_)) {
                        diag = diag.with_hint("use `.value` to unwrap `distinct` types explicitly");
                    }
                    self.diags.push(diag);
                }
                Type::Bool
            }

            BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte => {
                if lty != Type::Unknown && rty != Type::Unknown {
                    let valid = matches!(
                        (&lty, &rty),
                        (Type::Int, Type::Int)
                            | (Type::Float, Type::Float)
                            | (Type::Str, Type::Str)
                    );
                    if !valid {
                        let mut diag = Diagnostic::error(
                            "E0204",
                            "type-mismatch",
                            span,
                            format!(
                                "cannot order `{}` and `{}`",
                                lty.display_name(),
                                rty.display_name()
                            ),
                        );
                        if matches!(
                            (&lty, &rty),
                            (Type::Int, Type::Float) | (Type::Float, Type::Int)
                        ) {
                            diag = diag.with_hint("use `Float.from_int(...)` instead of implicit conversion");
                        } else if matches!(lty, Type::Distinct(_)) || matches!(rty, Type::Distinct(_)) {
                            diag = diag.with_hint("use `.value` to unwrap `distinct` types before ordering");
                        }
                        self.diags.push(diag);
                    }
                }
                Type::Bool
            }

            BinOp::And | BinOp::Or => {
                self.expect_type(&lty, &Type::Bool, left.span, "logical operator requires `Bool`");
                self.expect_type(&rty, &Type::Bool, right.span, "logical operator requires `Bool`");
                Type::Bool
            }
        }
    }

    fn emit_numeric_op_error(&mut self, op: BinOp, lty: &Type, rty: &Type, span: Span) {
        let op_str = match op {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            _ => "op",
        };
        let mut diag = Diagnostic::error(
            "E0204",
            "type-mismatch",
            span,
            format!(
                "invalid operands for `{}`: `{}` and `{}`",
                op_str,
                lty.display_name(),
                rty.display_name()
            ),
        );
        if matches!(
            (lty, rty),
            (Type::Int, Type::Float) | (Type::Float, Type::Int)
        ) {
            diag = diag.with_hint(
                "Monster has zero implicit coercions; convert `Int` using `Float.from_int(...)`",
            );
        } else if matches!(lty, Type::Distinct(_)) || matches!(rty, Type::Distinct(_)) {
            diag = diag.with_hint("unwrap `distinct` types with `.value` before arithmetic");
        } else if op == BinOp::Add && *lty == Type::Str && *rty == Type::Str {
            diag = diag.with_hint("use `Str.concat(a, b)` to concatenate strings");
        }
        self.diags.push(diag);
    }

    // -------------------------------------------------------------------------
    // Capabilities
    // -------------------------------------------------------------------------

    fn require_capability(&mut self, cap: &str, span: Span, reason: &str) {
        if self.allowed_caps.contains(cap) {
            return;
        }
        let fn_label = self
            .current_fn_name
            .as_deref()
            .unwrap_or("<anonymous>");
        if self.in_contract {
            self.diags.push(
                Diagnostic::error(
                    "E0401",
                    "capability-required",
                    span,
                    format!("{} inside pure contract of `{}`", reason, fn_label),
                )
                .with_hint("`requires` and `ensures` contracts must be pure and cannot use capabilities"),
            );
            return;
        }

        let mut new_uses = self.current_fn_uses.clone();
        new_uses.insert(cap.to_string());
        let uses_list: Vec<String> = new_uses.into_iter().collect();
        let fix = format!("fn {}(...) uses ({})", fn_label, uses_list.join(", "));
        self.diags.push(
            Diagnostic::error(
                "E0401",
                "capability-required",
                span,
                format!("function `{}` uses capability `{}` without declaring `uses ({})`", fn_label, cap, cap),
            )
            .with_hint(format!(
                "add `uses ({})` to `{}` signature or wrap in a `with` block",
                cap, fn_label
            ))
            .with_fix(fix),
        );
    }

    fn check_cap_override(&mut self, ov: &CapOverride) -> Option<String> {
        match (ov.cap.as_str(), ov.method.as_str()) {
            ("Clock", "fixed") => {
                if self.expect_arg_count("Clock.fixed", 1, ov.args.len(), ov.span) {
                    let ty = self.check_expr(&ov.args[0], Some(&Type::Int));
                    self.expect_type(&ty, &Type::Int, ov.args[0].span, "`Clock.fixed` expects `Int`");
                } else {
                    self.check_args_fallback(&ov.args);
                }
                Some("Clock".to_string())
            }
            ("Env", "mock") => {
                if self.expect_arg_count("Env.mock", 2, ov.args.len(), ov.span) {
                    let t0 = self.check_expr(&ov.args[0], Some(&Type::Str));
                    self.expect_type(&t0, &Type::Str, ov.args[0].span, "`Env.mock` key must be `Str`");
                    let t1 = self.check_expr(&ov.args[1], Some(&Type::Str));
                    self.expect_type(&t1, &Type::Str, ov.args[1].span, "`Env.mock` value must be `Str`");
                } else {
                    self.check_args_fallback(&ov.args);
                }
                Some("Env".to_string())
            }
            ("Rand", "seeded") => {
                if self.expect_arg_count("Rand.seeded", 1, ov.args.len(), ov.span) {
                    let ty = self.check_expr(&ov.args[0], Some(&Type::Int));
                    self.expect_type(&ty, &Type::Int, ov.args[0].span, "`Rand.seeded` expects `Int`");
                } else {
                    self.check_args_fallback(&ov.args);
                }
                Some("Rand".to_string())
            }
            _ => {
                self.check_args_fallback(&ov.args);
                self.diags.push(
                    Diagnostic::error(
                        "E0401",
                        "invalid-capability-override",
                        ov.span,
                        format!("unsupported capability override `{}.{}`", ov.cap, ov.method),
                    )
                    .with_hint("supported overrides are `Clock.fixed(ms)`, `Env.mock(key, val)`, and `Rand.seeded(seed)`"),
                );
                None
            }
        }
    }

    // -------------------------------------------------------------------------
    // Pattern Matching & Exhaustiveness (E0205)
    // -------------------------------------------------------------------------

    fn check_match_expr(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        match_span: Span,
        expected: Option<&Type>,
    ) -> (Type, bool) {
        let scrut_ty = self.check_expr(scrutinee, None);

        let mut inferred_arm_ty: Option<Type> = expected.cloned();
        let mut all_diverge = !arms.is_empty();

        for arm in arms {
            self.push_scope();
            self.check_pattern(&arm.pattern, &scrut_ty);
            let (arm_ty, arm_out) =
                self.check_expr_with_outcome(&arm.body, inferred_arm_ty.as_ref(), false);
            self.pop_scope();

            if !arm_out.diverges {
                all_diverge = false;
                match &inferred_arm_ty {
                    None => {
                        if arm_ty != Type::Unknown {
                            inferred_arm_ty = Some(arm_ty);
                        }
                    }
                    Some(exp) => {
                        self.expect_type(
                            &arm_ty,
                            exp,
                            arm.body.span,
                            "match arm type does not match previous arms",
                        );
                    }
                }
            }
        }

        let patterns: Vec<&Pattern> = arms.iter().map(|a| &a.pattern).collect();
        self.check_exhaustiveness(&scrut_ty, &patterns, match_span);

        (inferred_arm_ty.unwrap_or(Type::Unit), all_diverge)
    }

    fn check_pattern(&mut self, pat: &Pattern, scrut_ty: &Type) {
        match pat {
            Pattern::Wildcard(span) => {
                self.record_node_type(*span, scrut_ty);
            }
            Pattern::Ident(name, span) => {
                if name == "None" && matches!(scrut_ty, Type::Option(_)) {
                    // Handle ASTs where `None` was represented as Ident
                    self.record_node_type(*span, scrut_ty);
                    return;
                }
                self.bind_var(name, scrut_ty.clone(), false, *span);
                self.record_node_type(*span, scrut_ty);
            }
            Pattern::Int(_, span) => {
                self.expect_type(
                    scrut_ty,
                    &Type::Int,
                    *span,
                    "integer pattern does not match scrutinee type",
                );
                self.record_node_type(*span, &Type::Int);
            }
            Pattern::Bool(_, span) => {
                self.expect_type(
                    scrut_ty,
                    &Type::Bool,
                    *span,
                    "boolean pattern does not match scrutinee type",
                );
                self.record_node_type(*span, &Type::Bool);
            }
            Pattern::Str(_, span) => {
                self.expect_type(
                    scrut_ty,
                    &Type::Str,
                    *span,
                    "string pattern does not match scrutinee type",
                );
                self.record_node_type(*span, &Type::Str);
            }
            Pattern::Variant {
                enum_name,
                variant_name,
                bindings,
                span,
            } => {
                self.record_node_type(*span, scrut_ty);
                match scrut_ty {
                    Type::Option(inner) => {
                        if let Some(en) = enum_name {
                            if en != "Option" {
                                self.diags.push(Diagnostic::error(
                                    "E0204",
                                    "type-mismatch",
                                    *span,
                                    format!("expected `Option` pattern, found `{}.{}`", en, variant_name),
                                ));
                                return;
                            }
                        }
                        match variant_name.as_str() {
                            "Some" => {
                                if bindings.len() != 1 {
                                    self.diags.push(Diagnostic::error(
                                        "E0204",
                                        "pattern-arity-mismatch",
                                        *span,
                                        format!("`Some` pattern expects 1 binding, found {}", bindings.len()),
                                    ));
                                } else {
                                    self.check_pattern(&bindings[0], inner);
                                }
                            }
                            "None" => {
                                if !bindings.is_empty() {
                                    self.diags.push(Diagnostic::error(
                                        "E0204",
                                        "pattern-arity-mismatch",
                                        *span,
                                        "`None` pattern takes no bindings",
                                    ));
                                }
                            }
                            other => {
                                self.diags.push(Diagnostic::error(
                                    "E0102",
                                    "unknown-variant",
                                    *span,
                                    format!("`Option` has no variant `{}`", other),
                                ));
                            }
                        }
                    }

                    Type::Result(ok, err) => {
                        if let Some(en) = enum_name {
                            if en != "Result" {
                                self.diags.push(Diagnostic::error(
                                    "E0204",
                                    "type-mismatch",
                                    *span,
                                    format!("expected `Result` pattern, found `{}.{}`", en, variant_name),
                                ));
                                return;
                            }
                        }
                        match variant_name.as_str() {
                            "Ok" => {
                                if bindings.len() != 1 {
                                    self.diags.push(Diagnostic::error(
                                        "E0204",
                                        "pattern-arity-mismatch",
                                        *span,
                                        format!("`Ok` pattern expects 1 binding, found {}", bindings.len()),
                                    ));
                                } else {
                                    self.check_pattern(&bindings[0], ok);
                                }
                            }
                            "Err" => {
                                if bindings.len() != 1 {
                                    self.diags.push(Diagnostic::error(
                                        "E0204",
                                        "pattern-arity-mismatch",
                                        *span,
                                        format!("`Err` pattern expects 1 binding, found {}", bindings.len()),
                                    ));
                                } else {
                                    self.check_pattern(&bindings[0], err);
                                }
                            }
                            other => {
                                self.diags.push(Diagnostic::error(
                                    "E0102",
                                    "unknown-variant",
                                    *span,
                                    format!("`Result` has no variant `{}`", other),
                                ));
                            }
                        }
                    }

                    Type::Enum(ename) | Type::Error(ename) => {
                        if let Some(en) = enum_name {
                            if en != ename {
                                self.diags.push(Diagnostic::error(
                                    "E0204",
                                    "type-mismatch",
                                    *span,
                                    format!(
                                        "pattern `{}.{}` does not match scrutinee type `{}`",
                                        en, variant_name, ename
                                    ),
                                ));
                                return;
                            }
                        }
                        let info = if matches!(scrut_ty, Type::Enum(_)) {
                            self.checked.enums.get(ename).cloned()
                        } else {
                            self.checked.errors.get(ename).cloned()
                        };
                        if let Some(info) = info {
                            if let Some(v) = info.variants.iter().find(|v| v.name == *variant_name) {
                                if bindings.len() != v.fields.len() {
                                    self.diags.push(Diagnostic::error(
                                        "E0204",
                                        "pattern-arity-mismatch",
                                        *span,
                                        format!(
                                            "variant `{}.{}` has {} field(s), found {} binding(s)",
                                            ename,
                                            variant_name,
                                            v.fields.len(),
                                            bindings.len()
                                        ),
                                    ));
                                } else {
                                    for (b, (_, fty)) in bindings.iter().zip(v.fields.iter()) {
                                        self.check_pattern(b, fty);
                                    }
                                }
                            } else {
                                self.diags.push(Diagnostic::error(
                                    "E0102",
                                    "unknown-variant",
                                    *span,
                                    format!("`{}` has no variant `{}`", ename, variant_name),
                                ));
                            }
                        }
                    }

                    Type::Unknown => {}

                    other => {
                        self.diags.push(Diagnostic::error(
                            "E0204",
                            "type-mismatch",
                            *span,
                            format!(
                                "variant pattern `{}` cannot match value of type `{}`",
                                variant_name,
                                other.display_name()
                            ),
                        ));
                    }
                }
            }
        }
    }

    fn check_exhaustiveness(&mut self, scrut_ty: &Type, patterns: &[&Pattern], span: Span) {
        if patterns.iter().any(|p| Self::is_catch_all(p)) {
            return;
        }
        let missing = self.missing_patterns(scrut_ty, patterns);
        if !missing.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    "E0205",
                    "non-exhaustive-match",
                    span,
                    format!(
                        "non-exhaustive `match` on `{}`: missing pattern(s): {}",
                        scrut_ty.display_name(),
                        missing.join(", ")
                    ),
                )
                .with_hint(format!("add arm(s) for: {}", missing.join(", "))),
            );
        }
    }

    fn is_catch_all(pat: &Pattern) -> bool {
        match pat {
            Pattern::Wildcard(_) => true,
            Pattern::Ident(name, _) => name != "None",
            _ => false,
        }
    }

    fn missing_patterns(&self, scrut_ty: &Type, patterns: &[&Pattern]) -> Vec<String> {
        if patterns.iter().any(|p| Self::is_catch_all(p)) {
            return Vec::new();
        }
        match scrut_ty {
            Type::Bool => {
                let has_true = patterns.iter().any(|p| matches!(p, Pattern::Bool(true, _)));
                let has_false = patterns.iter().any(|p| matches!(p, Pattern::Bool(false, _)));
                let mut missing = Vec::new();
                if !has_true {
                    missing.push("true".to_string());
                }
                if !has_false {
                    missing.push("false".to_string());
                }
                missing
            }
            Type::Option(inner) => {
                let mut missing = Vec::new();
                let some_inners: Vec<&Pattern> = patterns
                    .iter()
                    .filter_map(|p| match p {
                        Pattern::Variant {
                            enum_name,
                            variant_name,
                            bindings,
                            ..
                        } if enum_name.as_deref().map_or(true, |en| en == "Option")
                            && variant_name == "Some"
                            && bindings.len() == 1 =>
                        {
                            Some(&bindings[0])
                        }
                        _ => None,
                    })
                    .collect();
                if some_inners.is_empty() {
                    missing.push("Option.Some(_)".to_string());
                } else {
                    for m in self.missing_patterns(inner, &some_inners) {
                        missing.push(format!("Option.Some({})", m));
                    }
                }
                let has_none = patterns.iter().any(|p| match p {
                    Pattern::Variant {
                        enum_name,
                        variant_name,
                        ..
                    } => {
                        enum_name.as_deref().map_or(true, |en| en == "Option")
                            && variant_name == "None"
                    }
                    Pattern::Ident(n, _) => n == "None",
                    _ => false,
                });
                if !has_none {
                    missing.push("Option.None".to_string());
                }
                missing
            }
            Type::Result(ok, err) => {
                let mut missing = Vec::new();
                let ok_inners: Vec<&Pattern> = patterns
                    .iter()
                    .filter_map(|p| match p {
                        Pattern::Variant {
                            enum_name,
                            variant_name,
                            bindings,
                            ..
                        } if enum_name.as_deref().map_or(true, |en| en == "Result")
                            && variant_name == "Ok"
                            && bindings.len() == 1 =>
                        {
                            Some(&bindings[0])
                        }
                        _ => None,
                    })
                    .collect();
                if ok_inners.is_empty() {
                    missing.push("Result.Ok(_)".to_string());
                } else {
                    for m in self.missing_patterns(ok, &ok_inners) {
                        missing.push(format!("Result.Ok({})", m));
                    }
                }
                let err_inners: Vec<&Pattern> = patterns
                    .iter()
                    .filter_map(|p| match p {
                        Pattern::Variant {
                            enum_name,
                            variant_name,
                            bindings,
                            ..
                        } if enum_name.as_deref().map_or(true, |en| en == "Result")
                            && variant_name == "Err"
                            && bindings.len() == 1 =>
                        {
                            Some(&bindings[0])
                        }
                        _ => None,
                    })
                    .collect();
                if err_inners.is_empty() {
                    missing.push("Result.Err(_)".to_string());
                } else {
                    for m in self.missing_patterns(err, &err_inners) {
                        missing.push(format!("Result.Err({})", m));
                    }
                }
                missing
            }
            Type::Enum(ename) | Type::Error(ename) => {
                let info = if matches!(scrut_ty, Type::Enum(_)) {
                    self.checked.enums.get(ename)
                } else {
                    self.checked.errors.get(ename)
                };
                let Some(info) = info else {
                    return Vec::new();
                };
                let mut missing = Vec::new();
                for v in &info.variants {
                    let matching: Vec<&[Pattern]> = patterns
                        .iter()
                        .filter_map(|p| match p {
                            Pattern::Variant {
                                enum_name,
                                variant_name,
                                bindings,
                                ..
                            } if enum_name.as_deref().map_or(true, |en| en == ename)
                                && variant_name == &v.name =>
                            {
                                Some(bindings.as_slice())
                            }
                            _ => None,
                        })
                        .collect();
                    if matching.is_empty() {
                        if v.fields.is_empty() {
                            missing.push(format!("{}.{}", ename, v.name));
                        } else {
                            let wildcards = vec!["_"; v.fields.len()].join(", ");
                            missing.push(format!("{}.{}({})", ename, v.name, wildcards));
                        }
                    } else if v.fields.len() == 1 {
                        let sub_pats: Vec<&Pattern> = matching
                            .iter()
                            .filter_map(|b| b.first())
                            .collect();
                        if !sub_pats.is_empty() {
                            for m in self.missing_patterns(&v.fields[0].1, &sub_pats) {
                                missing.push(format!("{}.{}({})", ename, v.name, m));
                            }
                        }
                    }
                }
                missing
            }
            Type::Unknown => Vec::new(),
            _ => vec!["_".to_string()],
        }
    }

    // -------------------------------------------------------------------------
    // Type Compatibility & Utilities
    // -------------------------------------------------------------------------

    fn types_compatible(&self, actual: &Type, expected: &Type) -> bool {
        if *actual == Type::Unknown || *expected == Type::Unknown {
            return true;
        }
        match (actual, expected) {
            (Type::List(a), Type::List(b)) => self.types_compatible(a, b),
            (Type::Option(a), Type::Option(b)) => self.types_compatible(a, b),
            (Type::Result(a1, a2), Type::Result(b1, b2)) => {
                self.types_compatible(a1, b1) && self.types_compatible(a2, b2)
            }
            _ => actual == expected,
        }
    }

    fn expect_type(&mut self, actual: &Type, expected: &Type, span: Span, context: &str) {
        if self.types_compatible(actual, expected) {
            return;
        }
        let mut diag = Diagnostic::error(
            "E0204",
            "type-mismatch",
            span,
            format!(
                "{}: expected `{}`, found `{}`",
                context,
                expected.display_name(),
                actual.display_name()
            ),
        );
        if matches!(
            (actual, expected),
            (Type::Int, Type::Float) | (Type::Float, Type::Int)
        ) {
            diag = diag.with_hint(
                "Monster does not implicitly coerce `Int` and `Float`; use `Float.from_int(...)`",
            );
        } else if matches!(actual, Type::Distinct(_)) || matches!(expected, Type::Distinct(_)) {
            diag = diag.with_hint(
                "distinct types never implicitly convert; use `.value` to unwrap or `TypeName(...)` / `.parse(...)` to wrap",
            );
        }
        self.diags.push(diag);
    }

    fn expect_arg_count(
        &mut self,
        name: &str,
        expected: usize,
        actual: usize,
        span: Span,
    ) -> bool {
        if expected != actual {
            self.diags.push(Diagnostic::error(
                "E0204",
                "arity-mismatch",
                span,
                format!("`{}` expects {} argument(s), found {}", name, expected, actual),
            ));
            false
        } else {
            true
        }
    }

    fn check_args_fallback(&mut self, args: &[Expr]) {
        for arg in args {
            self.check_expr(arg, None);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Field, Param};

    fn sp(id: usize) -> Span {
        let start = id * 10 + 1;
        let end = start + 5;
        Span::new(start, end, id + 1, 1, id + 1, 6)
    }

    fn te(name: &str, id: usize) -> TypeExpr {
        TypeExpr::Named {
            name: name.into(),
            args: vec![],
            span: sp(id),
        }
    }

    fn te_generic(name: &str, args: Vec<TypeExpr>, id: usize) -> TypeExpr {
        TypeExpr::Named {
            name: name.into(),
            args,
            span: sp(id),
        }
    }

    fn e(kind: ExprKind, id: usize) -> Expr {
        Expr { kind, span: sp(id) }
    }

    fn ident(name: &str, id: usize) -> Expr {
        e(ExprKind::Ident(name.into()), id)
    }

    fn field(base: Expr, name: &str, id: usize) -> Expr {
        e(
            ExprKind::Field {
                base: Box::new(base),
                name: name.into(),
            },
            id,
        )
    }

    fn call(callee: Expr, args: Vec<Expr>, id: usize) -> Expr {
        e(
            ExprKind::Call {
                callee: Box::new(callee),
                args,
            },
            id,
        )
    }

    fn bin(op: BinOp, left: Expr, right: Expr, id: usize) -> Expr {
        e(
            ExprKind::Binary {
                op,
                left: Box::new(left),
                right: Box::new(right),
            },
            id,
        )
    }

    fn simple_fn(
        name: &str,
        params: Vec<(&str, TypeExpr, usize)>,
        ret_type: Option<TypeExpr>,
        err_type: Option<TypeExpr>,
        uses: Vec<&str>,
        stmts: Vec<Stmt>,
        id: usize,
    ) -> Item {
        Item::Fn(FnDecl {
            name: name.into(),
            params: params
                .into_iter()
                .map(|(n, ty, pid)| Param {
                    name: n.into(),
                    ty,
                    span: sp(pid),
                })
                .collect(),
            ret_type,
            err_type,
            uses: uses.into_iter().map(Into::into).collect(),
            requires: vec![],
            ensures: vec![],
            body: Block {
                stmts,
                span: sp(id + 1),
            },
            span: sp(id),
        })
    }

    fn has_code(diags: &DiagnosticBag, code: &str) -> bool {
        diags.items.iter().any(|d| d.code == code)
    }

    #[test]
    fn test_duplicate_declarations_e0101() {
        let prog = Program {
            items: vec![
                Item::Struct(StructDecl {
                    name: "User".into(),
                    fields: vec![Field {
                        name: "id".into(),
                        ty: te("Int", 2),
                        span: sp(2),
                    }],
                    span: sp(1),
                }),
                Item::Enum(EnumDecl {
                    name: "User".into(),
                    variants: vec![],
                    span: sp(3),
                }),
                Item::TypeAlias(TypeAliasDecl {
                    name: "Int".into(),
                    distinct: true,
                    base: te("Int", 5),
                    refinement: None,
                    span: sp(4),
                }),
                simple_fn("foo", vec![], None, None, vec![], vec![], 10),
                simple_fn("foo", vec![], None, None, vec![], vec![], 20),
            ],
        };
        let (_, diags) = check(&prog);
        assert_eq!(
            diags.items.iter().filter(|d| d.code == "E0101").count(),
            3
        );
    }

    #[test]
    fn test_no_shadowing_e0201_and_unused_e0202_and_mut_e0203() {
        // 1) Shadowing parameter in body -> E0201
        // 2) Reassigning immutable local -> E0203
        // 3) Unused local -> E0202
        let prog = Program {
            items: vec![simple_fn(
                "demo",
                vec![("x", te("Int", 2), 3)],
                Some(te("Int", 4)),
                None,
                vec![],
                vec![
                    Stmt::Let {
                        name: "x".into(),
                        mutable: false,
                        ty: None,
                        value: e(ExprKind::Int(10), 5),
                        span: sp(6),
                    },
                    Stmt::Let {
                        name: "y".into(),
                        mutable: false,
                        ty: None,
                        value: e(ExprKind::Int(1), 7),
                        span: sp(8),
                    },
                    Stmt::Assign {
                        target: ident("y", 9),
                        value: e(ExprKind::Int(2), 10),
                        span: sp(11),
                    },
                    Stmt::Let {
                        name: "unused_var".into(),
                        mutable: false,
                        ty: None,
                        value: e(ExprKind::Int(99), 12),
                        span: sp(13),
                    },
                    Stmt::Return {
                        value: Some(ident("x", 14)),
                        span: sp(15),
                    },
                ],
                1,
            )],
        };
        let (_, diags) = check(&prog);
        assert!(has_code(&diags, "E0201"));
        assert!(has_code(&diags, "E0203"));
        assert!(has_code(&diags, "E0202"));
    }

    #[test]
    fn test_underscore_exempt_from_unused_and_sibling_scopes_allowed() {
        let prog = Program {
            items: vec![simple_fn(
                "ok_fn",
                vec![("_ignored", te("Int", 2), 3)],
                Some(te("Int", 4)),
                None,
                vec![],
                vec![
                    Stmt::For {
                        var: "i".into(),
                        iter: ForIter::Range {
                            start: e(ExprKind::Int(0), 5),
                            end: e(ExprKind::Int(3), 6),
                            inclusive: false,
                        },
                        body: Block {
                            stmts: vec![Stmt::Expr(call(
                                ident("assert", 7),
                                vec![bin(BinOp::Gte, ident("i", 8), e(ExprKind::Int(0), 9), 10)],
                                11,
                            ))],
                            span: sp(12),
                        },
                        span: sp(13),
                    },
                    Stmt::For {
                        var: "i".into(),
                        iter: ForIter::Range {
                            start: e(ExprKind::Int(0), 14),
                            end: e(ExprKind::Int(2), 15),
                            inclusive: true,
                        },
                        body: Block {
                            stmts: vec![Stmt::Expr(call(
                                ident("assert", 16),
                                vec![bin(BinOp::Gte, ident("i", 17), e(ExprKind::Int(0), 18), 19)],
                                20,
                            ))],
                            span: sp(21),
                        },
                        span: sp(22),
                    },
                    Stmt::Return {
                        value: Some(e(ExprKind::Int(0), 23)),
                        span: sp(24),
                    },
                ],
                1,
            )],
        };
        let (_, diags) = check(&prog);
        assert!(!diags.has_errors(), "unexpected errors: {:?}", diags.items);
    }

    #[test]
    fn test_strict_typing_no_int_float_coercion_and_distinct() {
        let prog = Program {
            items: vec![
                Item::TypeAlias(TypeAliasDecl {
                    name: "UserId".into(),
                    distinct: true,
                    base: te("Str", 2),
                    refinement: None,
                    span: sp(1),
                }),
                simple_fn(
                    "bad",
                    vec![("uid", te("UserId", 4), 5)],
                    None,
                    None,
                    vec![],
                    vec![
                        // Int + Float -> E0204
                        Stmt::Let {
                            name: "_a".into(),
                            mutable: false,
                            ty: None,
                            value: bin(
                                BinOp::Add,
                                e(ExprKind::Int(1), 6),
                                e(ExprKind::Float(2.0), 7),
                                8,
                            ),
                            span: sp(9),
                        },
                        // UserId == Str -> E0204
                        Stmt::Let {
                            name: "_b".into(),
                            mutable: false,
                            ty: None,
                            value: bin(
                                BinOp::Eq,
                                ident("uid", 10),
                                e(ExprKind::Str("abc".into()), 11),
                                12,
                            ),
                            span: sp(13),
                        },
                    ],
                    3,
                ),
            ],
        };
        let (_, diags) = check(&prog);
        assert_eq!(diags.items.iter().filter(|d| d.code == "E0204").count(), 2);
    }

    #[test]
    fn test_distinct_unwrap_and_float_from_int() {
        let prog = Program {
            items: vec![
                Item::TypeAlias(TypeAliasDecl {
                    name: "UserId".into(),
                    distinct: true,
                    base: te("Str", 2),
                    refinement: None,
                    span: sp(1),
                }),
                simple_fn(
                    "good",
                    vec![("n", te("Int", 4), 5)],
                    Some(te("Float", 6)),
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "uid".into(),
                            mutable: false,
                            ty: None,
                            value: call(ident("UserId", 7), vec![e(ExprKind::Str("u1".into()), 8)], 9),
                            span: sp(10),
                        },
                        Stmt::Let {
                            name: "raw".into(),
                            mutable: false,
                            ty: Some(te("Str", 11)),
                            value: field(ident("uid", 12), "value", 13),
                            span: sp(14),
                        },
                        Stmt::Expr(call(
                            ident("assert_eq", 15),
                            vec![field(ident("raw", 16), "len", 17)],
                            18,
                        )), // wait: assert_eq needs 2 args, let's fix!
                    ],
                    3,
                ),
            ],
        };
        // Fix up the test AST cleanly with 2 args for assert_eq and return Float.from_int(n)
        let mut prog = prog;
        if let Item::Fn(ref mut f) = prog.items[1] {
            f.body.stmts[2] = Stmt::Expr(call(
                ident("assert_eq", 15),
                vec![
                    call(field(ident("raw", 16), "len", 17), vec![], 18),
                    call(field(ident("Str", 19), "len", 20), vec![e(ExprKind::Str("u1".into()), 21)], 22),
                ],
                23,
            ));
            f.body.stmts.push(Stmt::Return {
                value: Some(call(
                    field(ident("Float", 24), "from_int", 25),
                    vec![ident("n", 26)],
                    27,
                )),
                span: sp(28),
            });
        }
        let (checked, diags) = check(&prog);
        assert!(!diags.has_errors(), "unexpected errors: {:?}", diags.items);
        assert_eq!(checked.node_types.get(&Checker::span_key(sp(10))), Some(&Type::Distinct("UserId".into())));
    }

    #[test]
    fn test_refinements_e0301_e0302_and_parse() {
        let prog = Program {
            items: vec![
                Item::TypeAlias(TypeAliasDecl {
                    name: "Port".into(),
                    distinct: true,
                    base: te("Int", 2),
                    refinement: Some(Refinement::Range {
                        min: 1,
                        max: 65535,
                        inclusive: true,
                        span: sp(3),
                    }),
                    span: sp(1),
                }),
                Item::TypeAlias(TypeAliasDecl {
                    name: "NonEmpty".into(),
                    distinct: true,
                    base: te("Str", 5),
                    refinement: Some(Refinement::Predicate {
                        target: RefineTarget::Len,
                        op: BinOp::Gt,
                        value: 0,
                        span: sp(6),
                    }),
                    span: sp(4),
                }),
                simple_fn(
                    "check_ports",
                    vec![("raw", te("Int", 8), 9)],
                    None,
                    None,
                    vec![],
                    vec![
                        // OK literal
                        Stmt::Let {
                            name: "_ok".into(),
                            mutable: false,
                            ty: None,
                            value: call(ident("Port", 10), vec![e(ExprKind::Int(8080), 11)], 12),
                            span: sp(13),
                        },
                        // Out-of-range literal -> E0301
                        Stmt::Let {
                            name: "_bad_lit".into(),
                            mutable: false,
                            ty: None,
                            value: call(ident("Port", 14), vec![e(ExprKind::Int(70000), 15)], 16),
                            span: sp(17),
                        },
                        // Empty string literal -> E0301
                        Stmt::Let {
                            name: "_bad_str".into(),
                            mutable: false,
                            ty: None,
                            value: call(ident("NonEmpty", 18), vec![e(ExprKind::Str("".into()), 19)], 20),
                            span: sp(21),
                        },
                        // Non-literal variable -> E0302
                        Stmt::Let {
                            name: "_runtime".into(),
                            mutable: false,
                            ty: None,
                            value: call(ident("Port", 22), vec![ident("raw", 23)], 24),
                            span: sp(25),
                        },
                        // Runtime parse -> Result[Port, Str]
                        Stmt::Let {
                            name: "_parsed".into(),
                            mutable: false,
                            ty: Some(te_generic(
                                "Result",
                                vec![te("Port", 26), te("Str", 27)],
                                28,
                            )),
                            value: call(field(ident("Port", 29), "parse", 30), vec![ident("raw", 31)], 32),
                            span: sp(33),
                        },
                    ],
                    7,
                ),
            ],
        };
        let (_, diags) = check(&prog);
        assert_eq!(diags.items.iter().filter(|d| d.code == "E0301").count(), 2);
        assert_eq!(diags.items.iter().filter(|d| d.code == "E0302").count(), 1);
        assert!(!has_code(&diags, "E0204"));
    }

    #[test]
    fn test_safe_division_e0303() {
        let prog = Program {
            items: vec![
                Item::TypeAlias(TypeAliasDecl {
                    name: "NonZero".into(),
                    distinct: true,
                    base: te("Int", 2),
                    refinement: Some(Refinement::Predicate {
                        target: RefineTarget::It,
                        op: BinOp::Neq,
                        value: 0,
                        span: sp(3),
                    }),
                    span: sp(1),
                }),
                simple_fn(
                    "div_cases",
                    vec![
                        ("a", te("Int", 5), 6),
                        ("b", te("Int", 7), 8),
                        ("nz", te("NonZero", 9), 10),
                    ],
                    None,
                    None,
                    vec![],
                    vec![
                        // Safe: non-zero literal
                        Stmt::Let {
                            name: "_ok1".into(),
                            mutable: false,
                            ty: None,
                            value: bin(BinOp::Div, ident("a", 11), e(ExprKind::Int(2), 12), 13),
                            span: sp(14),
                        },
                        // Safe: NonZero refined divisor
                        Stmt::Let {
                            name: "_ok2".into(),
                            mutable: false,
                            ty: None,
                            value: bin(BinOp::Div, ident("a", 15), ident("nz", 16), 17),
                            span: sp(18),
                        },
                        // Unsafe: literal 0 -> E0303
                        Stmt::Let {
                            name: "_bad1".into(),
                            mutable: false,
                            ty: None,
                            value: bin(BinOp::Div, ident("a", 19), e(ExprKind::Int(0), 20), 21),
                            span: sp(22),
                        },
                        // Unsafe: unrefined Int -> E0303
                        Stmt::Let {
                            name: "_bad2".into(),
                            mutable: false,
                            ty: None,
                            value: bin(BinOp::Mod, ident("a", 23), ident("b", 24), 25),
                            span: sp(26),
                        },
                    ],
                    4,
                ),
            ],
        };
        let (_, diags) = check(&prog);
        assert_eq!(diags.items.iter().filter(|d| d.code == "E0303").count(), 2);
    }

    #[test]
    fn test_exhaustive_match_e0205() {
        let prog = Program {
            items: vec![
                Item::Enum(EnumDecl {
                    name: "Color".into(),
                    variants: vec![
                        Variant {
                            name: "Red".into(),
                            fields: vec![],
                            span: sp(2),
                        },
                        Variant {
                            name: "Green".into(),
                            fields: vec![],
                            span: sp(3),
                        },
                        Variant {
                            name: "Blue".into(),
                            fields: vec![],
                            span: sp(4),
                        },
                    ],
                    span: sp(1),
                }),
                simple_fn(
                    "match_test",
                    vec![
                        ("c", te("Color", 6), 7),
                        ("opt", te_generic("Option", vec![te("Int", 8)], 9), 10),
                    ],
                    Some(te("Int", 11)),
                    None,
                    vec![],
                    vec![
                        // Missing Blue -> E0205
                        Stmt::Let {
                            name: "x".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::Match {
                                    scrutinee: Box::new(ident("c", 12)),
                                    arms: vec![
                                        MatchArm {
                                            pattern: Pattern::Variant {
                                                enum_name: Some("Color".into()),
                                                variant_name: "Red".into(),
                                                bindings: vec![],
                                                span: sp(13),
                                            },
                                            body: e(ExprKind::Int(1), 14),
                                            span: sp(15),
                                        },
                                        MatchArm {
                                            pattern: Pattern::Variant {
                                                enum_name: Some("Color".into()),
                                                variant_name: "Green".into(),
                                                bindings: vec![],
                                                span: sp(16),
                                            },
                                            body: e(ExprKind::Int(2), 17),
                                            span: sp(18),
                                        },
                                    ],
                                },
                                19,
                            ),
                            span: sp(20),
                        },
                        // Exhaustive Option match
                        Stmt::Let {
                            name: "y".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::Match {
                                    scrutinee: Box::new(ident("opt", 21)),
                                    arms: vec![
                                        MatchArm {
                                            pattern: Pattern::Variant {
                                                enum_name: Some("Option".into()),
                                                variant_name: "Some".into(),
                                                bindings: vec![Pattern::Ident("v".into(), sp(22))],
                                                span: sp(23),
                                            },
                                            body: ident("v", 24),
                                            span: sp(25),
                                        },
                                        MatchArm {
                                            pattern: Pattern::Variant {
                                                enum_name: Some("Option".into()),
                                                variant_name: "None".into(),
                                                bindings: vec![],
                                                span: sp(26),
                                            },
                                            body: e(ExprKind::Int(0), 27),
                                            span: sp(28),
                                        },
                                    ],
                                },
                                29,
                            ),
                            span: sp(30),
                        },
                        Stmt::Return {
                            value: Some(bin(BinOp::Add, ident("x", 31), ident("y", 32), 33)),
                            span: sp(34),
                        },
                    ],
                    5,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        let e0205: Vec<&Diagnostic> = diags.items.iter().filter(|d| d.code == "E0205").collect();
        assert_eq!(e0205.len(), 1);
        assert!(e0205[0].hint.as_ref().unwrap().contains("Color.Blue"));
        assert_eq!(checked.node_types.get(&Checker::span_key(sp(22))), Some(&Type::Int));
    }

    #[test]
    fn test_capabilities_with_override_and_errors_e0401_e0402_e0403() {
        let prog = Program {
            items: vec![
                Item::ErrorDecl(ErrorDecl {
                    name: "AppErr".into(),
                    variants: vec![Variant {
                        name: "Boom".into(),
                        fields: vec![],
                        span: sp(2),
                    }],
                    span: sp(1),
                }),
                simple_fn(
                    "may_fail",
                    vec![],
                    Some(te("Int", 4)),
                    Some(te("AppErr", 5)),
                    vec![],
                    vec![Stmt::Fail {
                        value: field(ident("AppErr", 6), "Boom", 7),
                        span: sp(8),
                    }],
                    3,
                ),
                // Pure fn calling Io.println (E0401), calling may_fail without handling (E0403),
                // calling may_fail with ? without ! AppErr (E0402), and using with Clock.fixed (OK!)
                simple_fn(
                    "pure_caller",
                    vec![],
                    None,
                    None,
                    vec![],
                    vec![
                        Stmt::Expr(call(
                            field(ident("Io", 10), "println", 11),
                            vec![e(ExprKind::Str("hi".into()), 12)],
                            13,
                        )),
                        Stmt::Let {
                            name: "_unhandled".into(),
                            mutable: false,
                            ty: None,
                            value: call(ident("may_fail", 14), vec![], 15),
                            span: sp(16),
                        },
                        Stmt::Let {
                            name: "_bad_try".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::Try(Box::new(call(ident("may_fail", 17), vec![], 18))),
                                19,
                            ),
                            span: sp(20),
                        },
                        Stmt::Expr(e(
                            ExprKind::With {
                                overrides: vec![CapOverride {
                                    cap: "Clock".into(),
                                    method: "fixed".into(),
                                    args: vec![e(ExprKind::Int(1000), 21)],
                                    span: sp(22),
                                }],
                                body: Block {
                                    stmts: vec![Stmt::Let {
                                        name: "now".into(),
                                        mutable: false,
                                        ty: None,
                                        value: call(field(ident("Clock", 23), "now_ms", 24), vec![], 25),
                                        span: sp(26),
                                    }, Stmt::Expr(call(
                                        ident("assert_eq", 27),
                                        vec![ident("now", 28), e(ExprKind::Int(1000), 29)],
                                        30,
                                    ))],
                                    span: sp(31),
                                },
                            },
                            32,
                        )),
                    ],
                    9,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert!(has_code(&diags, "E0401"));
        assert!(has_code(&diags, "E0402"));
        assert!(has_code(&diags, "E0403"));
        assert_eq!(diags.items.len(), 3, "expected exactly E0401, E0402, E0403: {:?}", diags.items);
        assert_eq!(
            checked.node_errors.get(&Checker::span_key(sp(15))),
            Some(&Type::Error("AppErr".into()))
        );
    }

    #[test]
    fn test_catch_and_null_coalesce_and_contracts() {
        let mut f = match simple_fn(
            "inc_pos",
            vec![("x", te("Int", 2), 3)],
            Some(te("Int", 4)),
            Some(te("Str", 5)),
            vec![],
            vec![Stmt::Return {
                value: Some(bin(BinOp::Add, ident("x", 6), e(ExprKind::Int(1), 7), 8)),
                span: sp(9),
            }],
            1,
        ) {
            Item::Fn(fd) => fd,
            _ => unreachable!(),
        };
        f.requires = vec![bin(BinOp::Gt, ident("x", 10), e(ExprKind::Int(0), 11), 12)];
        f.ensures = vec![bin(BinOp::Gt, ident("result", 13), ident("x", 14), 15)];

        let test_item = Item::Test(TestDecl {
            name: "catch and ??".into(),
            body: Block {
                stmts: vec![
                    Stmt::Let {
                        name: "a".into(),
                        mutable: false,
                        ty: None,
                        value: e(
                            ExprKind::Catch {
                                expr: Box::new(call(
                                    ident("inc_pos", 20),
                                    vec![e(ExprKind::Int(5), 21)],
                                    22,
                                )),
                                err_var: "_e".into(),
                                handler: Block {
                                    stmts: vec![Stmt::Expr(e(ExprKind::Int(0), 23))],
                                    span: sp(24),
                                },
                            },
                            25,
                        ),
                        span: sp(26),
                    },
                    Stmt::Let {
                        name: "b".into(),
                        mutable: false,
                        ty: None,
                        value: e(
                            ExprKind::NullCoalesce {
                                expr: Box::new(call(
                                    ident("inc_pos", 27),
                                    vec![e(ExprKind::Int(1), 28)],
                                    29,
                                )),
                                fallback: Box::new(e(ExprKind::Int(0), 30)),
                            },
                            31,
                        ),
                        span: sp(32),
                    },
                    Stmt::Expr(call(
                        ident("assert_eq", 33),
                        vec![ident("a", 34), ident("b", 35)],
                        36,
                    )),
                ],
                span: sp(37),
            },
            span: sp(38),
        });

        let prog = Program {
            items: vec![Item::Fn(f), test_item],
        };
        let (_, diags) = check(&prog);
        assert!(!diags.has_errors(), "unexpected errors: {:?}", diags.items);
    }

    #[test]
    fn test_list_indexing_returns_option_and_push_requires_mut() {
        let prog = Program {
            items: vec![simple_fn(
                "list_ops",
                vec![],
                None,
                None,
                vec![],
                vec![
                    Stmt::Let {
                        name: "immut".into(),
                        mutable: false,
                        ty: None,
                        value: e(ExprKind::List(vec![e(ExprKind::Int(1), 2)]), 3),
                        span: sp(4),
                    },
                    // immut.push(2) -> E0203
                    Stmt::Expr(call(
                        field(ident("immut", 5), "push", 6),
                        vec![e(ExprKind::Int(2), 7)],
                        8,
                    )),
                    // immut[0] has type Option[Int]
                    Stmt::Let {
                        name: "item".into(),
                        mutable: false,
                        ty: Some(te_generic("Option", vec![te("Int", 9)], 10)),
                        value: e(
                            ExprKind::Index {
                                base: Box::new(ident("immut", 11)),
                                index: Box::new(e(ExprKind::Int(0), 12)),
                            },
                            13,
                        ),
                        span: sp(14),
                    },
                    Stmt::Expr(call(
                        ident("assert", 15),
                        vec![call(field(ident("item", 16), "is_some", 17), vec![], 18)],
                        19,
                    )),
                ],
                1,
            )],
        };
        let (checked, diags) = check(&prog);
        assert!(has_code(&diags, "E0203"));
        assert_eq!(diags.items.len(), 1);
        assert_eq!(
            checked.node_types.get(&Checker::span_key(sp(13))),
            Some(&Type::Option(Box::new(Type::Int)))
        );
    }

    #[test]
    fn test_impure_contract_rejected_e0401() {
        let mut f = match simple_fn(
            "bad_contract",
            vec![("x", te("Int", 2), 3)],
            Some(te("Int", 4)),
            None,
            vec!["Io"],
            vec![Stmt::Return {
                value: Some(ident("x", 5)),
                span: sp(6),
            }],
            1,
        ) {
            Item::Fn(fd) => fd,
            _ => unreachable!(),
        };
        f.requires = vec![bin(
            BinOp::Gt,
            call(field(ident("Clock", 7), "now_ms", 8), vec![], 9),
            e(ExprKind::Int(0), 10),
            11,
        )];
        let prog = Program {
            items: vec![Item::Fn(f)],
        };
        let (_, diags) = check(&prog);
        assert!(has_code(&diags, "E0401"));
    }

    #[test]
    fn test_bool_and_result_exhaustiveness_e0205() {
        let prog = Program {
            items: vec![simple_fn(
                "exh",
                vec![
                    ("b", te("Bool", 2), 3),
                    ("r", te_generic("Result", vec![te("Int", 4), te("Str", 5)], 6), 7),
                ],
                None,
                None,
                vec![],
                vec![
                    Stmt::Expr(e(
                        ExprKind::Match {
                            scrutinee: Box::new(ident("b", 8)),
                            arms: vec![MatchArm {
                                pattern: Pattern::Bool(true, sp(9)),
                                body: e(ExprKind::Unit, 10),
                                span: sp(11),
                            }],
                        },
                        12,
                    )),
                    Stmt::Expr(e(
                        ExprKind::Match {
                            scrutinee: Box::new(ident("r", 13)),
                            arms: vec![MatchArm {
                                pattern: Pattern::Variant {
                                    enum_name: Some("Result".into()),
                                    variant_name: "Ok".into(),
                                    bindings: vec![Pattern::Wildcard(sp(14))],
                                    span: sp(15),
                                },
                                body: e(ExprKind::Unit, 16),
                                span: sp(17),
                            }],
                        },
                        18,
                    )),
                ],
                1,
            )],
        };
        let (_, diags) = check(&prog);
        let e0205: Vec<&Diagnostic> = diags.items.iter().filter(|d| d.code == "E0205").collect();
        assert_eq!(e0205.len(), 2);
        assert!(e0205[0].hint.as_ref().unwrap().contains("false"));
        assert!(e0205[1].hint.as_ref().unwrap().contains("Result.Err(_)"));
    }

    #[test]
    fn test_struct_enum_payload_match_and_builtins() {
        let prog = Program {
            items: vec![
                Item::Struct(StructDecl {
                    name: "Counter".into(),
                    fields: vec![
                        Field {
                            name: "n".into(),
                            ty: te("Int", 2),
                            span: sp(2),
                        },
                        Field {
                            name: "label".into(),
                            ty: te("Str", 3),
                            span: sp(3),
                        },
                    ],
                    span: sp(1),
                }),
                Item::Enum(EnumDecl {
                    name: "Status".into(),
                    variants: vec![
                        Variant {
                            name: "Active".into(),
                            fields: vec![],
                            span: sp(5),
                        },
                        Variant {
                            name: "Suspended".into(),
                            fields: vec![Field {
                                name: "reason".into(),
                                ty: te("Str", 6),
                                span: sp(6),
                            }],
                            span: sp(7),
                        },
                    ],
                    span: sp(4),
                }),
                simple_fn(
                    "builtins_and_adt",
                    vec![("st", te("Status", 9), 10)],
                    Some(te("Str", 11)),
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "c".into(),
                            mutable: true,
                            ty: None,
                            value: e(
                                ExprKind::StructLit {
                                    name: "Counter".into(),
                                    fields: vec![
                                        ("n".into(), e(ExprKind::Int(-5), 12)),
                                        ("label".into(), e(ExprKind::Str(" hi ".into()), 13)),
                                    ],
                                },
                                14,
                            ),
                            span: sp(15),
                        },
                        Stmt::Assign {
                            target: field(ident("c", 16), "n", 17),
                            value: call(
                                field(ident("Int", 18), "abs", 19),
                                vec![field(ident("c", 20), "n", 21)],
                                22,
                            ),
                            span: sp(23),
                        },
                        Stmt::Let {
                            name: "xs".into(),
                            mutable: true,
                            ty: Some(te_generic("List", vec![te("Int", 24)], 25)),
                            value: e(ExprKind::List(vec![]), 26),
                            span: sp(27),
                        },
                        Stmt::Expr(call(
                            field(ident("xs", 28), "push", 29),
                            vec![field(ident("c", 30), "n", 31)],
                            32,
                        )),
                        Stmt::Let {
                            name: "q".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                field(ident("Int", 33), "div", 34),
                                vec![e(ExprKind::Int(10), 35), e(ExprKind::Int(2), 36)],
                                37,
                            ),
                            span: sp(38),
                        },
                        Stmt::Let {
                            name: "qv".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                field(ident("q", 39), "unwrap_or", 40),
                                vec![e(ExprKind::Int(0), 41)],
                                42,
                            ),
                            span: sp(43),
                        },
                        Stmt::Let {
                            name: "s1".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                field(ident("Str", 44), "concat", 45),
                                vec![
                                    call(
                                        field(ident("Int", 46), "to_str", 47),
                                        vec![ident("qv", 48)],
                                        49,
                                    ),
                                    call(
                                        field(field(ident("c", 50), "label", 51), "trim", 52),
                                        vec![],
                                        53,
                                    ),
                                ],
                                54,
                            ),
                            span: sp(55),
                        },
                        Stmt::Let {
                            name: "_has".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                field(ident("s1", 56), "contains", 57),
                                vec![e(ExprKind::Str("hi".into()), 58)],
                                59,
                            ),
                            span: sp(60),
                        },
                        Stmt::Let {
                            name: "_ft".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                field(ident("Float", 61), "to_str", 62),
                                vec![e(ExprKind::Float(1.5), 63)],
                                64,
                            ),
                            span: sp(65),
                        },
                        Stmt::Let {
                            name: "_bt".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                field(ident("Bool", 66), "to_str", 67),
                                vec![e(ExprKind::Bool(true), 68)],
                                69,
                            ),
                            span: sp(70),
                        },
                        Stmt::Return {
                            value: Some(e(
                                ExprKind::Match {
                                    scrutinee: Box::new(ident("st", 71)),
                                    arms: vec![
                                        MatchArm {
                                            pattern: Pattern::Variant {
                                                enum_name: Some("Status".into()),
                                                variant_name: "Active".into(),
                                                bindings: vec![],
                                                span: sp(72),
                                            },
                                            body: ident("s1", 73),
                                            span: sp(74),
                                        },
                                        MatchArm {
                                            pattern: Pattern::Variant {
                                                enum_name: Some("Status".into()),
                                                variant_name: "Suspended".into(),
                                                bindings: vec![Pattern::Ident("r".into(), sp(75))],
                                                span: sp(76),
                                            },
                                            body: ident("r", 77),
                                            span: sp(78),
                                        },
                                    ],
                                },
                                79,
                            )),
                            span: sp(80),
                        },
                    ],
                    8,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert!(!diags.has_errors(), "unexpected errors: {:?}", diags.items);
        assert_eq!(checked.node_types.get(&Checker::span_key(sp(75))), Some(&Type::Str));
    }

    #[test]
    fn test_for_shadowing_e0201_and_neg_refinement_e0301() {
        let prog = Program {
            items: vec![
                Item::TypeAlias(TypeAliasDecl {
                    name: "Pos".into(),
                    distinct: true,
                    base: te("Int", 2),
                    refinement: Some(Refinement::Predicate {
                        target: RefineTarget::It,
                        op: BinOp::Gt,
                        value: 0,
                        span: sp(3),
                    }),
                    span: sp(1),
                }),
                simple_fn(
                    "edge_checks",
                    vec![],
                    None,
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "i".into(),
                            mutable: false,
                            ty: None,
                            value: e(ExprKind::Int(10), 5),
                            span: sp(6),
                        },
                        Stmt::For {
                            var: "i".into(),
                            iter: ForIter::Range {
                                start: e(ExprKind::Int(0), 7),
                                end: e(ExprKind::Int(3), 8),
                                inclusive: false,
                            },
                            body: Block {
                                stmts: vec![Stmt::Expr(call(
                                    ident("assert", 9),
                                    vec![bin(BinOp::Gte, ident("i", 10), e(ExprKind::Int(0), 11), 12)],
                                    13,
                                ))],
                                span: sp(14),
                            },
                            span: sp(15),
                        },
                        Stmt::Let {
                            name: "_bad_pos".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                ident("Pos", 16),
                                vec![e(
                                    ExprKind::Unary {
                                        op: UnaryOp::Neg,
                                        expr: Box::new(e(ExprKind::Int(5), 17)),
                                    },
                                    18,
                                )],
                                19,
                            ),
                            span: sp(20),
                        },
                    ],
                    4,
                ),
            ],
        };
        let (_, diags) = check(&prog);
        assert!(has_code(&diags, "E0201"));
        assert!(has_code(&diags, "E0301"));
    }

    #[test]
    fn test_env_mock_and_rand_seeded_with_blocks() {
        let prog = Program {
            items: vec![simple_fn(
                "mocked_pure",
                vec![],
                Some(te("Int", 2)),
                None,
                vec![],
                vec![Stmt::Return {
                    value: Some(e(
                        ExprKind::With {
                            overrides: vec![
                                CapOverride {
                                    cap: "Env".into(),
                                    method: "mock".into(),
                                    args: vec![
                                        e(ExprKind::Str("MODE".into()), 3),
                                        e(ExprKind::Str("test".into()), 4),
                                    ],
                                    span: sp(5),
                                },
                                CapOverride {
                                    cap: "Rand".into(),
                                    method: "seeded".into(),
                                    args: vec![e(ExprKind::Int(42), 6)],
                                    span: sp(7),
                                },
                            ],
                            body: Block {
                                stmts: vec![
                                    Stmt::Let {
                                        name: "m".into(),
                                        mutable: false,
                                        ty: None,
                                        value: call(
                                            field(ident("Env", 8), "get", 9),
                                            vec![e(ExprKind::Str("MODE".into()), 10)],
                                            11,
                                        ),
                                        span: sp(12),
                                    },
                                    Stmt::Expr(call(
                                        ident("assert", 13),
                                        vec![call(
                                            field(ident("m", 14), "is_some", 15),
                                            vec![],
                                            16,
                                        )],
                                        17,
                                    )),
                                    Stmt::Expr(call(
                                        field(ident("Rand", 18), "int", 19),
                                        vec![e(ExprKind::Int(1), 20), e(ExprKind::Int(10), 21)],
                                        22,
                                    )),
                                ],
                                span: sp(23),
                            },
                        },
                        24,
                    )),
                    span: sp(25),
                }],
                1,
            )],
        };
        let (_, diags) = check(&prog);
        assert!(!diags.has_errors(), "unexpected errors: {:?}", diags.items);
    }
}
