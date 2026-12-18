use std::collections::{BTreeSet, HashMap, HashSet};

use crate::ast::{
    BinOp, Block, CapOverride, ClosureParam, EnumDecl, ErrorDecl, Expr, ExprKind, ExternFnDecl,
    FStrPart, FnDecl, ForIter, ImplDecl, Item, MatchArm, Param, Pattern, Program, RefineTarget,
    Refinement, Stmt, StructDecl, TestDecl, TraitDecl, TypeAliasDecl, TypeExpr, TypeParam, UnaryOp,
    Variant,
};
use crate::diag::{Diagnostic, DiagnosticBag};
use crate::span::Span;
use crate::types::{
    CheckedProgram, EnumInfo, ExternFnSig, FnSig, SelfMode, StructInfo, TraitInfo, Type,
    TypeAliasInfo, VariantInfo,
};

const VALID_CAPS: &[&str] = &[
    "Io", "Clock", "Env", "Rand", "Net", "Fs", "Ffi", "Db", "Process",
];
const BUILTIN_TYPES: &[&str] = &[
    "Int", "Int32", "Byte", "Float", "Bool", "Str", "Unit", "DbConn", "TcpConn", "TcpListener",
    "HttpReq", "HttpRes", "ProcessOut", "List", "Map", "Set", "Option", "Result", "Task",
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
    scope_depth: usize,
}

#[derive(Debug, Clone, Copy)]
struct StmtOutcome {
    diverges: bool,
}

struct PendingBoundCheck {
    type_params: Vec<(String, Option<String>)>,
    type_args: Vec<Type>,
    span: Span,
}

struct ClosureContext {
    base_scope_idx: usize,
    captures: Vec<(String, Type)>,
    captured_names: HashSet<String>,
    rejected_muts: HashSet<String>,
    infer_ret: bool,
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
    scope_depths: Vec<usize>,
    closure_stack: Vec<ClosureContext>,
    active_type_params: HashMap<String, Option<String>>,
    current_self_type: Option<Type>,
    pending_bound_checks: Vec<PendingBoundCheck>,
    raw_type_aliases: HashMap<String, TypeAliasDecl>,
    raw_structs: HashMap<String, StructDecl>,
    raw_enums: HashMap<String, EnumDecl>,
    raw_errors: HashMap<String, ErrorDecl>,
    raw_traits: HashMap<String, TraitDecl>,
    raw_impls: Vec<ImplDecl>,
    raw_fns: HashMap<String, FnDecl>,
    raw_extern_fns: HashMap<String, ExternFnDecl>,
    /// Keyed by `(TypeName, MethodName)`: `(impl_type_params, impl_target_type)`
    method_impl_info: HashMap<(String, String), (Vec<(String, Option<String>)>, Type)>,
    /// Keyed by `(TypeName, TraitName)`: impl-level type params for conditional trait impls
    trait_impl_bounds: HashMap<(String, String), Vec<(String, Option<String>)>>,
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
                traits: HashMap::new(),
                trait_impls: HashSet::new(),
                methods: HashMap::new(),
                functions: HashMap::new(),
                extern_fns: HashMap::new(),
                node_types: HashMap::new(),
                node_errors: HashMap::new(),
                generic_calls: HashMap::new(),
                method_targets: HashMap::new(),
                closure_captures: HashMap::new(),
                json_types: BTreeSet::new(),
                needs_sqlite: false,
                needs_tls: false,
                needs_pthread: false,
                needs_zlib: false,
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
            scope_depths: Vec::new(),
            closure_stack: Vec::new(),
            active_type_params: HashMap::new(),
            current_self_type: None,
            pending_bound_checks: Vec::new(),
            raw_type_aliases: HashMap::new(),
            raw_structs: HashMap::new(),
            raw_enums: HashMap::new(),
            raw_errors: HashMap::new(),
            raw_traits: HashMap::new(),
            raw_impls: Vec::new(),
            raw_fns: HashMap::new(),
            raw_extern_fns: HashMap::new(),
            method_impl_info: HashMap::new(),
            trait_impl_bounds: HashMap::new(),
        }
    }

    fn span_key(span: Span) -> (u32, usize, usize) {
        (span.file_id, span.start, span.end)
    }

    fn record_node_type(&mut self, span: Span, ty: &Type) {
        self.checked.node_types.insert(Self::span_key(span), ty.clone());
    }

    fn record_node_error(&mut self, span: Span, err_ty: &Type) {
        self.checked
            .node_errors
            .insert(Self::span_key(span), err_ty.clone());
    }

    fn record_generic_call(&mut self, span: Span, args: Vec<Type>) {
        self.checked.generic_calls.insert(Self::span_key(span), args);
    }

    fn record_method_target(&mut self, span: Span, type_name: &str, method: &str) {
        self.checked
            .method_targets
            .insert(Self::span_key(span), (type_name.to_string(), method.to_string()));
    }

    // -------------------------------------------------------------------------
    // Pass 1: Symbol Collection & Type Resolution
    // -------------------------------------------------------------------------

    fn register_builtin_structs(&mut self) {
        self.checked.structs.insert(
            "HttpReq".into(),
            StructInfo {
                name: "HttpReq".into(),
                type_params: vec![],
                fields: vec![
                    ("method".into(), Type::Str),
                    ("path".into(), Type::Str),
                    ("body".into(), Type::Str),
                    (
                        "headers".into(),
                        Type::Map(Box::new(Type::Str), Box::new(Type::Str)),
                    ),
                ],
            },
        );
        self.checked.structs.insert(
            "HttpRes".into(),
            StructInfo {
                name: "HttpRes".into(),
                type_params: vec![],
                fields: vec![
                    ("status".into(), Type::Int),
                    ("body".into(), Type::Str),
                    ("content_type".into(), Type::Str),
                ],
            },
        );
        self.checked.structs.insert(
            "ProcessOut".into(),
            StructInfo {
                name: "ProcessOut".into(),
                type_params: vec![],
                fields: vec![
                    ("code".into(), Type::Int),
                    ("stdout".into(), Type::Str),
                    ("stderr".into(), Type::Str),
                ],
            },
        );
    }

    fn collect_declarations(&mut self, program: &Program) {
        self.register_builtin_structs();
        let mut declared_types: HashMap<String, Span> = HashMap::new();

        for item in &program.items {
            match item {
                Item::Import(_) => {}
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
                Item::Trait(decl) => {
                    if self.check_dup_type(&decl.name, decl.span, &mut declared_types) {
                        self.raw_traits.insert(decl.name.clone(), decl.clone());
                    }
                }
                Item::Impl(decl) => {
                    self.raw_impls.push(decl.clone());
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
                    } else if self.raw_fns.contains_key(&decl.name)
                        || self.raw_extern_fns.contains_key(&decl.name)
                    {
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
                Item::ExternFn(decl) => {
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
                    } else if self.raw_fns.contains_key(&decl.name)
                        || self.raw_extern_fns.contains_key(&decl.name)
                    {
                        self.diags.push(
                            Diagnostic::error(
                                "E0101",
                                "duplicate-symbol",
                                decl.span,
                                format!("duplicate function declaration `{}`", decl.name),
                            )
                            .with_hint(format!(
                                "rename or remove the duplicate `extern fn {}`",
                                decl.name
                            )),
                        );
                    } else {
                        self.raw_extern_fns.insert(decl.name.clone(), decl.clone());
                    }
                }
                Item::Test(_) => {}
            }
        }

        // Resolve type aliases (with cycle detection)
        let mut alias_names: Vec<String> = self.raw_type_aliases.keys().cloned().collect();
        alias_names.sort();
        let mut visiting = HashSet::new();
        for name in alias_names {
            self.resolve_type_alias(&name, &mut visiting);
        }

        // Resolve structs
        let mut struct_names: Vec<String> = self.raw_structs.keys().cloned().collect();
        struct_names.sort();
        for sname in struct_names {
            let decl = self.raw_structs.get(&sname).unwrap().clone();
            let type_params = self.resolve_type_params(&decl.type_params);
            self.set_active_type_params(&type_params);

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
            self.active_type_params.clear();
            self.checked.structs.insert(
                decl.name.clone(),
                StructInfo {
                    name: decl.name,
                    type_params,
                    fields,
                },
            );
        }

        // Resolve enums
        let mut enum_names: Vec<String> = self.raw_enums.keys().cloned().collect();
        enum_names.sort();
        for ename in enum_names {
            let decl = self.raw_enums.get(&ename).unwrap().clone();
            let type_params = self.resolve_type_params(&decl.type_params);
            self.set_active_type_params(&type_params);
            let variants = self.resolve_variants(&decl.name, "enum", &decl.variants);
            self.active_type_params.clear();
            self.checked.enums.insert(
                decl.name.clone(),
                EnumInfo {
                    name: decl.name,
                    type_params,
                    variants,
                },
            );
        }

        // Resolve errors
        let mut error_names: Vec<String> = self.raw_errors.keys().cloned().collect();
        error_names.sort();
        for err_name in error_names {
            let decl = self.raw_errors.get(&err_name).unwrap().clone();
            let variants = self.resolve_variants(&decl.name, "error", &decl.variants);
            self.checked.errors.insert(
                decl.name.clone(),
                EnumInfo {
                    name: decl.name,
                    type_params: Vec::new(),
                    variants,
                },
            );
        }

        // Resolve traits
        let mut trait_names: Vec<String> = self.raw_traits.keys().cloned().collect();
        trait_names.sort();
        for tname in trait_names {
            let decl = self.raw_traits.get(&tname).unwrap().clone();
            self.current_self_type = Some(Type::TypeParam("Self".into()));
            let mut seen_methods = HashSet::new();
            let mut methods = Vec::with_capacity(decl.methods.len());
            for tm in &decl.methods {
                if !seen_methods.insert(tm.name.clone()) {
                    self.diags.push(
                        Diagnostic::error(
                            "E0101",
                            "duplicate-symbol",
                            tm.span,
                            format!("duplicate method `{}` in trait `{}`", tm.name, decl.name),
                        )
                        .with_hint("each trait method must have a unique name"),
                    );
                    continue;
                }
                let sig = self.resolve_fn_sig(
                    &tm.name,
                    Vec::new(),
                    &tm.params,
                    &tm.ret_type,
                    &tm.err_type,
                    &tm.uses,
                    tm.span,
                    true,
                );
                methods.push(sig);
            }
            self.current_self_type = None;
            self.checked.traits.insert(
                decl.name.clone(),
                TraitInfo {
                    name: decl.name,
                    methods,
                },
            );
        }

        // Resolve impls
        let impl_list = self.raw_impls.clone();
        for decl in impl_list {
            self.resolve_impl_decl(&decl);
        }

        // Resolve function signatures
        let mut fn_names: Vec<String> = self.raw_fns.keys().cloned().collect();
        fn_names.sort();
        for fname in fn_names {
            let decl = self.raw_fns.get(&fname).unwrap().clone();
            let fn_tps = self.resolve_type_params(&decl.type_params);
            self.set_active_type_params(&fn_tps);
            let sig = self.resolve_fn_sig(
                &decl.name,
                fn_tps,
                &decl.params,
                &decl.ret_type,
                &decl.err_type,
                &decl.uses,
                decl.span,
                false,
            );
            self.active_type_params.clear();
            self.checked.functions.insert(decl.name, sig);
        }

        // Resolve extern function signatures
        let mut ext_names: Vec<String> = self.raw_extern_fns.keys().cloned().collect();
        ext_names.sort();
        for ename in ext_names {
            let decl = self.raw_extern_fns.get(&ename).unwrap().clone();
            let sig = self.resolve_fn_sig(
                &decl.name,
                Vec::new(),
                &decl.params,
                &decl.ret_type,
                &None,
                &[],
                decl.span,
                false,
            );
            let c_name = decl.c_name.unwrap_or_else(|| decl.name.clone());
            self.checked.extern_fns.insert(
                decl.name.clone(),
                ExternFnSig {
                    name: decl.name,
                    c_name,
                    params: sig.params,
                    ret: sig.ret,
                },
            );
        }

        // Now that all trait_impls are collected, run all deferred trait-bound checks
        self.flush_bound_checks();
    }

    fn resolve_type_params(&mut self, tps: &[TypeParam]) -> Vec<(String, Option<String>)> {
        let mut seen = HashSet::new();
        let mut out = Vec::with_capacity(tps.len());
        for tp in tps {
            if !seen.insert(tp.name.clone()) {
                self.diags.push(
                    Diagnostic::error(
                        "E0101",
                        "duplicate-symbol",
                        tp.span,
                        format!("duplicate type parameter `{}`", tp.name),
                    )
                    .with_hint("each type parameter must have a unique name"),
                );
                continue;
            }
            if let Some(bound) = &tp.bound {
                if !self.raw_traits.contains_key(bound) && !self.checked.traits.contains_key(bound) {
                    self.diags.push(
                        Diagnostic::error(
                            "E0102",
                            "undefined-trait",
                            tp.span,
                            format!("unknown trait bound `{}` on type parameter `{}`", bound, tp.name),
                        )
                        .with_hint("declare the trait before using it as a bound"),
                    );
                }
            }
            out.push((tp.name.clone(), tp.bound.clone()));
        }
        out
    }

    fn set_active_type_params(&mut self, tps: &[(String, Option<String>)]) {
        self.active_type_params.clear();
        for (name, bound) in tps {
            self.active_type_params.insert(name.clone(), bound.clone());
        }
    }

    fn resolve_fn_sig(
        &mut self,
        fn_name: &str,
        type_params: Vec<(String, Option<String>)>,
        raw_params: &[Param],
        ret_type: &Option<TypeExpr>,
        err_type: &Option<TypeExpr>,
        raw_uses: &[String],
        span: Span,
        allow_self: bool,
    ) -> FnSig {
        let mut self_mode = None;
        let mut param_start = 0;

        if let Some(first) = raw_params.first() {
            if first.name == "self" {
                if allow_self {
                    self_mode = Some(if first.is_mut {
                        SelfMode::Mut
                    } else {
                        SelfMode::Borrow
                    });
                    param_start = 1;
                } else {
                    self.diags.push(Diagnostic::error(
                        "E0204",
                        "invalid-self",
                        first.span,
                        "`self` parameter is only valid in `impl` or `trait` methods",
                    ));
                    param_start = 1;
                }
            }
        }

        let mut seen_params = HashSet::new();
        let mut params = Vec::with_capacity(raw_params.len().saturating_sub(param_start));
        for p in &raw_params[param_start..] {
            if p.name == "self" {
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "invalid-self",
                    p.span,
                    "`self` must be the first parameter of a method",
                ));
                continue;
            }
            if !seen_params.insert(p.name.clone()) {
                self.diags.push(
                    Diagnostic::error(
                        "E0101",
                        "duplicate-symbol",
                        p.span,
                        format!("duplicate parameter `{}` in function `{}`", p.name, fn_name),
                    )
                    .with_hint("each parameter must have a unique name"),
                );
                continue;
            }
            let ty = self.resolve_type_expr(&p.ty);
            params.push((p.name.clone(), ty));
        }

        let ret = match ret_type {
            Some(te) => self.resolve_type_expr(te),
            None => Type::Unit,
        };
        let err = err_type.as_ref().map(|te| self.resolve_type_expr(te));

        let mut uses = BTreeSet::new();
        for cap in raw_uses {
            if !VALID_CAPS.contains(&cap.as_str()) {
                self.diags.push(
                    Diagnostic::error(
                        "E0401",
                        "invalid-capability",
                        span,
                        format!("unknown capability `{}` in function `{}`", cap, fn_name),
                    )
                    .with_hint(format!("valid capabilities are: {}", VALID_CAPS.join(", "))),
                );
            } else {
                uses.insert(cap.clone());
            }
        }

        FnSig {
            name: fn_name.to_string(),
            type_params,
            self_mode,
            params,
            ret,
            err,
            uses,
        }
    }

    fn resolve_impl_decl(&mut self, decl: &ImplDecl) {
        let impl_tps = self.resolve_type_params(&decl.type_params);
        self.set_active_type_params(&impl_tps);
        let target_ty = self.resolve_type_expr(&decl.target);

        let Some(type_name) = Self::impl_target_name(&target_ty) else {
            if target_ty != Type::Unknown {
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "invalid-impl-target",
                    decl.target.span(),
                    format!("cannot implement methods on type `{}`", target_ty.display_name()),
                ));
            }
            self.active_type_params.clear();
            return;
        };

        self.current_self_type = Some(target_ty.clone());
        let mut impl_methods: HashMap<String, FnSig> = HashMap::new();

        for m in &decl.methods {
            let m_tps = self.resolve_type_params(&m.type_params);
            for (tp_name, _) in &m_tps {
                if self.active_type_params.contains_key(tp_name) {
                    self.diags.push(Diagnostic::error(
                        "E0101",
                        "duplicate-symbol",
                        m.span,
                        format!(
                            "type parameter `{}` in method `{}` shadows `impl` type parameter",
                            tp_name, m.name
                        ),
                    ));
                }
            }
            for (tp_name, bound) in &m_tps {
                self.active_type_params.insert(tp_name.clone(), bound.clone());
            }

            let sig = self.resolve_fn_sig(
                &m.name,
                m_tps,
                &m.params,
                &m.ret_type,
                &m.err_type,
                &m.uses,
                m.span,
                true,
            );

            self.set_active_type_params(&impl_tps);

            let key = (type_name.clone(), m.name.clone());
            if self.checked.methods.contains_key(&key) {
                self.diags.push(Diagnostic::error(
                    "E0101",
                    "duplicate-symbol",
                    m.span,
                    format!("duplicate method `{}` for type `{}`", m.name, type_name),
                ));
            } else {
                self.checked.methods.insert(key.clone(), sig.clone());
                self.method_impl_info
                    .insert(key, (impl_tps.clone(), target_ty.clone()));
                impl_methods.insert(m.name.clone(), sig);
            }
        }

        self.current_self_type = None;
        self.active_type_params.clear();

        if let Some(trait_name) = &decl.trait_name {
            if let Some(trait_info) = self.checked.traits.get(trait_name).cloned() {
                if self
                    .checked
                    .trait_impls
                    .contains(&(type_name.clone(), trait_name.clone()))
                {
                    self.diags.push(Diagnostic::error(
                        "E0101",
                        "duplicate-trait-impl",
                        decl.span,
                        format!(
                            "duplicate implementation of trait `{}` for `{}`",
                            trait_name, type_name
                        ),
                    ));
                } else {
                    self.verify_trait_impl(
                        &type_name,
                        &target_ty,
                        &trait_info,
                        &impl_methods,
                        decl.span,
                        &decl.methods,
                    );
                    self.checked
                        .trait_impls
                        .insert((type_name.clone(), trait_name.clone()));
                    if !impl_tps.is_empty() {
                        self.trait_impl_bounds
                            .insert((type_name, trait_name.clone()), impl_tps);
                    }
                }
            } else {
                self.diags.push(
                    Diagnostic::error(
                        "E0102",
                        "undefined-trait",
                        decl.span,
                        format!("unknown trait `{}` in `impl`", trait_name),
                    )
                    .with_hint("declare the trait before implementing it"),
                );
            }
        }
    }

    fn verify_trait_impl(
        &mut self,
        type_name: &str,
        target_ty: &Type,
        trait_info: &TraitInfo,
        impl_methods: &HashMap<String, FnSig>,
        impl_span: Span,
        raw_methods: &[FnDecl],
    ) {
        let mut self_subst = HashMap::new();
        self_subst.insert("Self".to_string(), target_ty.clone());

        for tm in &trait_info.methods {
            let Some(im) = impl_methods.get(&tm.name) else {
                self.diags.push(
                    Diagnostic::error(
                        "E0103",
                        "missing-trait-method",
                        impl_span,
                        format!(
                            "type `{}` does not implement method `{}` required by trait `{}`",
                            type_name, tm.name, trait_info.name
                        ),
                    )
                    .with_hint(format!(
                        "add `fn {}(...)` to `impl {} for {}`",
                        tm.name, trait_info.name, type_name
                    )),
                );
                continue;
            };

            let m_span = raw_methods
                .iter()
                .find(|m| m.name == tm.name)
                .map(|m| m.span)
                .unwrap_or(impl_span);

            if im.self_mode != tm.self_mode {
                self.diags.push(Diagnostic::error(
                    "E0103",
                    "trait-method-mismatch",
                    m_span,
                    format!(
                        "method `{}.{}` receiver mode does not match trait `{}`",
                        type_name, tm.name, trait_info.name
                    ),
                ));
            }

            if im.params.len() != tm.params.len() {
                self.diags.push(Diagnostic::error(
                    "E0103",
                    "trait-method-mismatch",
                    m_span,
                    format!(
                        "method `{}.{}` has {} parameter(s), but trait `{}` requires {}",
                        type_name,
                        tm.name,
                        im.params.len(),
                        trait_info.name,
                        tm.params.len()
                    ),
                ));
            } else {
                for (idx, ((_, ip), (_, tp))) in im.params.iter().zip(tm.params.iter()).enumerate() {
                    let expected_p = Self::subst_type(tp, &self_subst);
                    if !self.types_compatible(ip, &expected_p) {
                        self.diags.push(Diagnostic::error(
                            "E0103",
                            "trait-method-mismatch",
                            m_span,
                            format!(
                                "parameter {} of `{}.{}` has type `{}`, but trait `{}` requires `{}`",
                                idx + 1,
                                type_name,
                                tm.name,
                                ip.display_name(),
                                trait_info.name,
                                expected_p.display_name()
                            ),
                        ));
                    }
                }
            }

            let expected_ret = Self::subst_type(&tm.ret, &self_subst);
            if !self.types_compatible(&im.ret, &expected_ret) {
                self.diags.push(Diagnostic::error(
                    "E0103",
                    "trait-method-mismatch",
                    m_span,
                    format!(
                        "method `{}.{}` returns `{}`, but trait `{}` requires `{}`",
                        type_name,
                        tm.name,
                        im.ret.display_name(),
                        trait_info.name,
                        expected_ret.display_name()
                    ),
                ));
            }

            let expected_err = tm.err.as_ref().map(|e| Self::subst_type(e, &self_subst));
            let err_matches = match (&im.err, &expected_err) {
                (None, None) => true,
                (Some(a), Some(b)) => self.types_compatible(a, b),
                _ => false,
            };
            if !err_matches {
                self.diags.push(Diagnostic::error(
                    "E0103",
                    "trait-method-mismatch",
                    m_span,
                    format!(
                        "method `{}.{}` error type does not match trait `{}`",
                        type_name, tm.name, trait_info.name
                    ),
                ));
            }

            if im.uses != tm.uses {
                self.diags.push(Diagnostic::error(
                    "E0103",
                    "trait-method-mismatch",
                    m_span,
                    format!(
                        "method `{}.{}` capability set `uses ({})` does not match trait `{}` `uses ({})`",
                        type_name,
                        tm.name,
                        im.uses.iter().cloned().collect::<Vec<_>>().join(", "),
                        trait_info.name,
                        tm.uses.iter().cloned().collect::<Vec<_>>().join(", ")
                    ),
                ));
            }
        }

        for m in raw_methods {
            if !trait_info.methods.iter().any(|tm| tm.name == m.name) {
                self.diags.push(Diagnostic::error(
                    "E0103",
                    "trait-method-mismatch",
                    m.span,
                    format!(
                        "method `{}` is not a member of trait `{}`",
                        m.name, trait_info.name
                    ),
                ));
            }
        }
    }

    fn impl_target_name(ty: &Type) -> Option<String> {
        match ty {
            Type::Struct(n)
            | Type::GenericStruct(n, _)
            | Type::Enum(n)
            | Type::GenericEnum(n, _)
            | Type::Distinct(n)
            | Type::Error(n) => Some(n.clone()),
            Type::Int => Some("Int".into()),
            Type::Int32 => Some("Int32".into()),
            Type::Byte => Some("Byte".into()),
            Type::Float => Some("Float".into()),
            Type::Bool => Some("Bool".into()),
            Type::Str => Some("Str".into()),
            _ => None,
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

    fn resolve_type_alias(
        &mut self,
        name: &str,
        visiting: &mut HashSet<String>,
    ) -> Option<TypeAliasInfo> {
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
            self.checked
                .type_aliases
                .insert(name.to_string(), info.clone());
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
        self.checked
            .type_aliases
            .insert(name.to_string(), info.clone());
        Some(info)
    }

    fn validate_refinement(&mut self, alias_name: &str, base: &Type, refinement: &Refinement) {
        let root_base = self.resolve_base_including_alias(base);
        match refinement {
            Refinement::Range {
                min,
                max,
                inclusive,
                span,
            } => {
                if !matches!(
                    root_base,
                    Type::Int | Type::Int32 | Type::Byte | Type::Unknown
                ) {
                    self.diags.push(Diagnostic::error(
                        "E0204",
                        "invalid-refinement",
                        *span,
                        format!(
                            "range refinement on `{}` requires an integer base type (`Int`, `Int32`, or `Byte`), found `{}`",
                            alias_name,
                            base.display_name()
                        ),
                    ));
                }
                let empty = if *inclusive { min > max } else { min >= max };
                if empty {
                    self.diags.push(Diagnostic::error(
                        "E0301",
                        "invalid-refinement",
                        *span,
                        format!("range refinement on `{}` is empty", alias_name),
                    ));
                }
            }
            Refinement::Predicate {
                target, op, span, ..
            } => {
                match target {
                    RefineTarget::It => {
                        if !matches!(
                            root_base,
                            Type::Int | Type::Int32 | Type::Byte | Type::Unknown
                        ) {
                            self.diags.push(Diagnostic::error(
                                "E0204",
                                "invalid-refinement",
                                *span,
                                format!(
                                    "`it` refinement on `{}` requires an integer base type (`Int`, `Int32`, or `Byte`), found `{}`",
                                    alias_name,
                                    base.display_name()
                                ),
                            ));
                        }
                    }
                    RefineTarget::Len => {
                        let ok = matches!(
                            root_base,
                            Type::Str | Type::List(_) | Type::Map(_, _) | Type::Set(_) | Type::Unknown
                        );
                        if !ok {
                            self.diags.push(Diagnostic::error(
                                "E0204",
                                "invalid-refinement",
                                *span,
                                format!(
                                    "`len` refinement on `{}` requires `Str`, `List`, `Map`, or `Set`, found `{}`",
                                    alias_name,
                                    base.display_name()
                                ),
                            ));
                        }
                    }
                }
                if !matches!(
                    op,
                    BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte
                ) {
                    self.diags.push(Diagnostic::error(
                        "E0204",
                        "invalid-refinement",
                        *span,
                        "refinement predicate operator must be a comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`)",
                    ));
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
            TypeExpr::Tuple { elems, .. } => {
                let resolved = elems
                    .iter()
                    .map(|e| self.resolve_type_expr_with_visiting(e, visiting))
                    .collect();
                Type::Tuple(resolved)
            }
            TypeExpr::Fn { params, ret, .. } => {
                let resolved_params = params
                    .iter()
                    .map(|p| self.resolve_type_expr_with_visiting(p, visiting))
                    .collect();
                let resolved_ret = self.resolve_type_expr_with_visiting(ret, visiting);
                Type::Fn {
                    params: resolved_params,
                    ret: Box::new(resolved_ret),
                }
            }
            TypeExpr::Named { name, args, span } => match name.as_str() {
                "Self" if self.current_self_type.is_some() => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    self.current_self_type.clone().unwrap()
                }
                _ if self.active_type_params.contains_key(name) => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::TypeParam(name.clone())
                }
                "Int" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::Int
                }
                "Int32" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::Int32
                }
                "Byte" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::Byte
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
                "DbConn" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::DbConn
                }
                "TcpConn" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::TcpConn
                }
                "TcpListener" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::TcpListener
                }
                "HttpReq" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::Struct("HttpReq".into())
                }
                "HttpRes" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::Struct("HttpRes".into())
                }
                "ProcessOut" => {
                    self.expect_type_arity(name, 0, args.len(), *span);
                    Type::Struct("ProcessOut".into())
                }
                "List" => {
                    if self.expect_type_arity(name, 1, args.len(), *span) {
                        let inner = self.resolve_type_expr_with_visiting(&args[0], visiting);
                        Type::List(Box::new(inner))
                    } else {
                        Type::List(Box::new(Type::Unknown))
                    }
                }
                "Map" => {
                    if self.expect_type_arity(name, 2, args.len(), *span) {
                        let k = self.resolve_type_expr_with_visiting(&args[0], visiting);
                        let v = self.resolve_type_expr_with_visiting(&args[1], visiting);
                        Type::Map(Box::new(k), Box::new(v))
                    } else {
                        Type::Map(Box::new(Type::Unknown), Box::new(Type::Unknown))
                    }
                }
                "Set" => {
                    if self.expect_type_arity(name, 1, args.len(), *span) {
                        let inner = self.resolve_type_expr_with_visiting(&args[0], visiting);
                        Type::Set(Box::new(inner))
                    } else {
                        Type::Set(Box::new(Type::Unknown))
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
                "Task" => {
                    if self.expect_type_arity(name, 1, args.len(), *span) {
                        let inner = self.resolve_type_expr_with_visiting(&args[0], visiting);
                        Type::Task(Box::new(inner))
                    } else {
                        Type::Task(Box::new(Type::Unknown))
                    }
                }
                _ => {
                    if self.raw_type_aliases.contains_key(name) {
                        self.expect_type_arity(name, 0, args.len(), *span);
                        if let Some(info) = self.resolve_type_alias(name, visiting) {
                            if info.distinct {
                                Type::Distinct(name.clone())
                            } else {
                                info.base
                            }
                        } else {
                            Type::Unknown
                        }
                    } else if let Some(sdecl) = self.raw_structs.get(name).cloned() {
                        if sdecl.type_params.is_empty() {
                            self.expect_type_arity(name, 0, args.len(), *span);
                            Type::Struct(name.clone())
                        } else if self.expect_type_arity(name, sdecl.type_params.len(), args.len(), *span) {
                            let resolved_args: Vec<Type> = args
                                .iter()
                                .map(|a| self.resolve_type_expr_with_visiting(a, visiting))
                                .collect();
                            let tps: Vec<(String, Option<String>)> = sdecl
                                .type_params
                                .iter()
                                .map(|tp| (tp.name.clone(), tp.bound.clone()))
                                .collect();
                            self.pending_bound_checks.push(PendingBoundCheck {
                                type_params: tps,
                                type_args: resolved_args.clone(),
                                span: *span,
                            });
                            Type::GenericStruct(name.clone(), resolved_args)
                        } else {
                            Type::GenericStruct(
                                name.clone(),
                                vec![Type::Unknown; sdecl.type_params.len()],
                            )
                        }
                    } else if let Some(edecl) = self.raw_enums.get(name).cloned() {
                        if edecl.type_params.is_empty() {
                            self.expect_type_arity(name, 0, args.len(), *span);
                            Type::Enum(name.clone())
                        } else if self.expect_type_arity(name, edecl.type_params.len(), args.len(), *span) {
                            let resolved_args: Vec<Type> = args
                                .iter()
                                .map(|a| self.resolve_type_expr_with_visiting(a, visiting))
                                .collect();
                            let tps: Vec<(String, Option<String>)> = edecl
                                .type_params
                                .iter()
                                .map(|tp| (tp.name.clone(), tp.bound.clone()))
                                .collect();
                            self.pending_bound_checks.push(PendingBoundCheck {
                                type_params: tps,
                                type_args: resolved_args.clone(),
                                span: *span,
                            });
                            Type::GenericEnum(name.clone(), resolved_args)
                        } else {
                            Type::GenericEnum(
                                name.clone(),
                                vec![Type::Unknown; edecl.type_params.len()],
                            )
                        }
                    } else if self.raw_errors.contains_key(name) {
                        self.expect_type_arity(name, 0, args.len(), *span);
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

    fn flush_bound_checks(&mut self) {
        let checks = std::mem::take(&mut self.pending_bound_checks);
        for check in checks {
            self.check_trait_bounds(&check.type_params, &check.type_args, check.span);
        }
    }

    fn check_trait_bounds(
        &mut self,
        type_params: &[(String, Option<String>)],
        type_args: &[Type],
        span: Span,
    ) {
        for ((tp_name, bound_opt), arg_ty) in type_params.iter().zip(type_args.iter()) {
            let Some(trait_name) = bound_opt else {
                continue;
            };
            if *arg_ty == Type::Unknown {
                continue;
            }
            if !self.type_satisfies_trait(arg_ty, trait_name) {
                self.diags.push(
                    Diagnostic::error(
                        "E0206",
                        "trait-bound-not-satisfied",
                        span,
                        format!(
                            "type `{}` does not implement trait `{}` (required by type parameter `{}`)",
                            arg_ty.display_name(),
                            trait_name,
                            tp_name
                        ),
                    )
                    .with_hint(format!(
                        "implement `impl {} for {}`",
                        trait_name,
                        arg_ty.display_name()
                    )),
                );
            }
        }
    }

    fn type_satisfies_trait(&self, ty: &Type, trait_name: &str) -> bool {
        if *ty == Type::Unknown {
            return true;
        }
        if let Type::TypeParam(tp_name) = ty {
            if tp_name == "Self" {
                return true;
            }
            return self
                .active_type_params
                .get(tp_name)
                .and_then(|b| b.as_deref())
                == Some(trait_name);
        }
        let Some(type_name) = Self::impl_target_name(ty) else {
            return false;
        };
        if !self
            .checked
            .trait_impls
            .contains(&(type_name.clone(), trait_name.to_string()))
        {
            return false;
        }
        if let Some(impl_tps) = self.trait_impl_bounds.get(&(type_name, trait_name.to_string())) {
            let args: &[Type] = match ty {
                Type::GenericStruct(_, a) | Type::GenericEnum(_, a) => a,
                _ => &[],
            };
            if args.len() == impl_tps.len() {
                for ((_, b_opt), a) in impl_tps.iter().zip(args.iter()) {
                    if let Some(b) = b_opt {
                        if !self.type_satisfies_trait(a, b) {
                            return false;
                        }
                    }
                }
            }
        }
        true
    }

    fn expect_type_arity(&mut self, name: &str, expected: usize, actual: usize, span: Span) -> bool {
        if expected != actual {
            self.diags.push(Diagnostic::error(
                "E0204",
                "type-arity-mismatch",
                span,
                format!(
                    "type `{}` expects {} type argument(s), found {}",
                    name, expected, actual
                ),
            ));
            false
        } else {
            true
        }
    }

    // -------------------------------------------------------------------------
    // Pass 2: Functions, Methods & Tests
    // -------------------------------------------------------------------------

    fn check_items(&mut self, program: &Program) {
        for item in &program.items {
            match item {
                Item::Fn(decl) => self.check_fn(decl),
                Item::Impl(decl) => self.check_impl(decl),
                Item::Test(decl) => self.check_test(decl),
                _ => {}
            }
        }
    }

    fn check_fn(&mut self, decl: &FnDecl) {
        let Some(sig) = self.checked.functions.get(&decl.name).cloned() else {
            return;
        };

        self.set_active_type_params(&sig.type_params);
        self.check_callable_body(
            &decl.name,
            &sig,
            None,
            &decl.params,
            &decl.requires,
            &decl.ensures,
            &decl.body,
            decl.span,
        );
        self.active_type_params.clear();
    }

    fn check_impl(&mut self, decl: &ImplDecl) {
        let impl_tps: Vec<(String, Option<String>)> = decl
            .type_params
            .iter()
            .map(|tp| (tp.name.clone(), tp.bound.clone()))
            .collect();
        self.set_active_type_params(&impl_tps);
        let target_ty = self.resolve_type_expr(&decl.target);
        self.flush_bound_checks();

        let Some(type_name) = Self::impl_target_name(&target_ty) else {
            self.active_type_params.clear();
            return;
        };

        self.current_self_type = Some(target_ty.clone());
        for m in &decl.methods {
            let Some(sig) = self
                .checked
                .methods
                .get(&(type_name.clone(), m.name.clone()))
                .cloned()
            else {
                continue;
            };
            self.set_active_type_params(&impl_tps);
            for (tp, b) in &sig.type_params {
                self.active_type_params.insert(tp.clone(), b.clone());
            }
            let fn_label = format!("{}.{}", type_name, m.name);
            let receiver = sig.self_mode.map(|mode| (target_ty.clone(), mode));
            self.check_callable_body(
                &fn_label,
                &sig,
                receiver,
                &m.params,
                &m.requires,
                &m.ensures,
                &m.body,
                m.span,
            );
        }
        self.current_self_type = None;
        self.active_type_params.clear();
    }

    #[allow(clippy::too_many_arguments)]
    fn check_callable_body(
        &mut self,
        fn_label: &str,
        sig: &FnSig,
        receiver: Option<(Type, SelfMode)>,
        raw_params: &[Param],
        requires: &[Expr],
        ensures: &[Expr],
        body: &Block,
        decl_span: Span,
    ) {
        self.scopes.clear();
        self.push_scope();
        self.current_fn_name = Some(fn_label.to_string());
        self.current_fn_uses = sig.uses.clone();
        self.allowed_caps = sig.uses.clone();
        self.fn_ret_type = sig.ret.clone();
        self.fn_err_type = sig.err.clone();
        self.in_test = false;
        self.in_contract = false;
        self.loop_depth = 0;
        self.scope_depths.clear();

        if self.contains_task_type(&sig.ret) {
            self.diags.push(Diagnostic::error(
                "E0405",
                "task-escapes-scope",
                decl_span,
                format!("function `{}` cannot return `Task[...]`", fn_label),
            ));
        }

        let mut param_start = 0;
        if let Some((self_ty, mode)) = receiver {
            if let Some(first) = raw_params.first().filter(|p| p.name == "self") {
                self.scopes.last_mut().unwrap().insert(
                    "self".to_string(),
                    VarInfo {
                        ty: self_ty,
                        mutable: mode == SelfMode::Mut,
                        used: false,
                        span: first.span,
                        is_param: true,
                        suppress_unused: true,
                        scope_depth: 0,
                    },
                );
                param_start = 1;
            }
        }

        let mut seen = HashSet::new();
        for p in &raw_params[param_start..] {
            if p.name == "self" || !seen.insert(p.name.clone()) {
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
                    mutable: p.is_mut,
                    used: false,
                    span: p.span,
                    is_param: true,
                    suppress_unused: p.name.starts_with('_'),
                    scope_depth: 0,
                },
            );
        }

        // Check requires contracts (pure!)
        if !requires.is_empty() {
            let saved_caps = self.allowed_caps.clone();
            let saved_err = self.fn_err_type.clone();
            self.allowed_caps.clear();
            self.fn_err_type = None;
            self.in_contract = true;
            for req in requires {
                let req_ty = self.check_expr(req, Some(&Type::Bool));
                self.expect_type(
                    &req_ty,
                    &Type::Bool,
                    req.span,
                    "`requires` contract must evaluate to `Bool`",
                );
            }
            self.in_contract = false;
            self.allowed_caps = saved_caps;
            self.fn_err_type = saved_err;
        }

        // Check ensures contracts (pure, with `result` in scope!)
        if !ensures.is_empty() {
            let saved_caps = self.allowed_caps.clone();
            let saved_err = self.fn_err_type.clone();
            self.allowed_caps.clear();
            self.fn_err_type = None;
            self.in_contract = true;
            self.push_scope();
            let result_depth = self.scopes.len().saturating_sub(1);
            self.scopes.last_mut().unwrap().insert(
                "result".to_string(),
                VarInfo {
                    ty: sig.ret.clone(),
                    mutable: false,
                    used: true,
                    span: decl_span,
                    is_param: false,
                    suppress_unused: true,
                    scope_depth: result_depth,
                },
            );
            for ens in ensures {
                let ens_ty = self.check_expr(ens, Some(&Type::Bool));
                self.expect_type(
                    &ens_ty,
                    &Type::Bool,
                    ens.span,
                    "`ensures` contract must evaluate to `Bool`",
                );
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
        let (body_ty, outcome) = self.check_block_inner(body, expected_body.as_ref(), false);
        if sig.ret != Type::Unit && !outcome.diverges {
            self.expect_type(
                &body_ty,
                &sig.ret,
                body.span,
                &format!(
                    "function `{}` must return `{}`",
                    fn_label,
                    sig.ret.display_name()
                ),
            );
        }
        if !outcome.diverges && self.contains_task_type(&body_ty) {
            self.diags.push(Diagnostic::error(
                "E0405",
                "task-escapes-scope",
                body.span,
                format!("function `{}` cannot return `Task[...]`", fn_label),
            ));
        }

        self.pop_scope();
        self.current_fn_name = None;
        self.current_fn_uses.clear();
        self.allowed_caps.clear();
        self.scope_depths.clear();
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
        self.scope_depths.clear();
        self.active_type_params.clear();

        self.check_block_inner(&decl.body, None, false);

        self.pop_scope();
        self.current_fn_name = None;
        self.allowed_caps.clear();
        self.in_test = false;
        self.scope_depths.clear();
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
        self.bind_var_with_kind(name, ty, mutable, span, false);
    }

    fn bind_var_with_kind(
        &mut self,
        name: &str,
        ty: Type,
        mutable: bool,
        span: Span,
        is_param: bool,
    ) {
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
        let depth = self.scopes.len().saturating_sub(1);
        if let Some(top) = self.scopes.last_mut() {
            top.insert(
                name.to_string(),
                VarInfo {
                    ty,
                    mutable,
                    used: false,
                    span,
                    is_param,
                    suppress_unused: name.starts_with('_'),
                    scope_depth: depth,
                },
            );
        }
    }

    fn lookup_var_at(&mut self, name: &str, span: Span) -> Option<(Type, bool)> {
        let mut found: Option<(usize, Type, bool)> = None;
        for (idx, scope) in self.scopes.iter_mut().enumerate().rev() {
            if let Some(info) = scope.get_mut(name) {
                info.used = true;
                found = Some((idx, info.ty.clone(), info.mutable));
                break;
            }
        }
        let (found_idx, ty, mutable) = found?;
        for ctx in self.closure_stack.iter_mut().rev() {
            if found_idx >= ctx.base_scope_idx {
                break;
            }
            if mutable {
                if ctx.rejected_muts.insert(name.to_string()) {
                    self.diags.push(
                        Diagnostic::error(
                            "E0204",
                            "mutable-capture",
                            span,
                            format!(
                                "cannot capture mutable variable `{}` in closure (closures capture values immutably)",
                                name
                            ),
                        )
                        .with_hint(format!(
                            "bind an immutable copy before the closure (e.g. `let {}_copy = {}`)",
                            name, name
                        )),
                    );
                }
            } else if ctx.captured_names.insert(name.to_string()) {
                ctx.captures.push((name.to_string(), ty.clone()));
            }
        }
        Some((ty, mutable))
    }

    fn lookup_var_scope_depth(&self, name: &str) -> Option<usize> {
        for scope in self.scopes.iter().rev() {
            if let Some(info) = scope.get(name) {
                return Some(info.scope_depth);
            }
        }
        None
    }

    fn root_var_scope_depth(&self, expr: &Expr) -> Option<usize> {
        match &expr.kind {
            ExprKind::Ident(name) => self.lookup_var_scope_depth(name),
            ExprKind::Field { base, .. }
            | ExprKind::TupleIndex { base, .. }
            | ExprKind::Index { base, .. }
            | ExprKind::IndexMulti { base, .. } => self.root_var_scope_depth(base),
            _ => None,
        }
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
                let annot_ty = ty.as_ref().map(|te| {
                    let t = self.resolve_type_expr(te);
                    self.flush_bound_checks();
                    t
                });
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

            Stmt::LetPattern {
                pattern,
                ty,
                value,
                span,
            } => {
                let annot_ty = ty.as_ref().map(|te| {
                    let t = self.resolve_type_expr(te);
                    self.flush_bound_checks();
                    t
                });
                let val_ty = self.check_expr(value, annot_ty.as_ref());
                let final_ty = if let Some(ref at) = annot_ty {
                    self.expect_type(
                        &val_ty,
                        at,
                        value.span,
                        "type mismatch in `let` destructuring",
                    );
                    if *at != Type::Unknown {
                        at.clone()
                    } else {
                        val_ty
                    }
                } else {
                    val_ty
                };
                self.check_bind_pattern(pattern, &final_ty);
                self.record_node_type(*span, &final_ty);
                (Type::Unit, StmtOutcome { diverges: false })
            }

            Stmt::Assign { target, value, span } => {
                match &target.kind {
                    ExprKind::Index { base, index } => {
                        let idx_refs = [index.as_ref()];
                        self.check_index_assign(
                            target.span,
                            base,
                            &idx_refs,
                            false,
                            value,
                            *span,
                        );
                    }
                    ExprKind::IndexMulti { base, indices } => {
                        let idx_refs: Vec<&Expr> = indices.iter().collect();
                        self.check_index_assign(target.span, base, &idx_refs, true, value, *span);
                    }
                    _ => {
                        let target_ty = self.check_assign_target(target, *span);
                        let val_ty = self.check_expr(value, Some(&target_ty));
                        self.expect_type(
                            &val_ty,
                            &target_ty,
                            value.span,
                            "type mismatch in assignment",
                        );
                        self.check_assign_task_escape(target, &val_ty, &target_ty, *span);
                    }
                }
                (Type::Unit, StmtOutcome { diverges: false })
            }

            Stmt::Return { value, span } => {
                let in_infer_closure = self.closure_stack.last().map_or(false, |c| c.infer_ret);
                let ret_target = self.fn_ret_type.clone();
                match value {
                    Some(expr) => {
                        let expected_expr = if ret_target == Type::Unknown {
                            None
                        } else {
                            Some(&ret_target)
                        };
                        let val_ty = self.check_expr(expr, expected_expr);
                        if in_infer_closure && self.fn_ret_type == Type::Unknown {
                            if val_ty != Type::Unknown {
                                self.fn_ret_type = val_ty.clone();
                            }
                        } else {
                            self.expect_type(
                                &val_ty,
                                &ret_target,
                                *span,
                                "return value type does not match function return type",
                            );
                        }
                        if self.contains_task_type(&val_ty) {
                            self.diags.push(Diagnostic::error(
                                "E0405",
                                "task-escapes-scope",
                                *span,
                                "cannot return `Task[...]` from function or `scope`",
                            ));
                        }
                    }
                    None => {
                        if in_infer_closure && self.fn_ret_type == Type::Unknown {
                            self.fn_ret_type = Type::Unit;
                        } else if ret_target != Type::Unit && ret_target != Type::Unknown {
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
                            self.diags.push(Diagnostic::error(
                                "E0402",
                                "error-propagation",
                                *span,
                                format!(
                                    "`fail` error type `{}` does not match declared `! {}`",
                                    val_ty.display_name(),
                                    err_ty.display_name()
                                ),
                            ));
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
                self.expect_type(
                    &cond_ty,
                    &Type::Bool,
                    cond.span,
                    "`while` condition must be `Bool`",
                );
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
                                self.diags.push(Diagnostic::error(
                                    "E0204",
                                    "type-mismatch",
                                    iter_expr.span,
                                    format!(
                                        "`for` requires a `List[T]` or integer range, found `{}`",
                                        other.display_name()
                                    ),
                                ));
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

            Stmt::ForPattern {
                pattern,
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
                                self.diags.push(Diagnostic::error(
                                    "E0204",
                                    "type-mismatch",
                                    iter_expr.span,
                                    format!(
                                        "`for` requires a `List[T]` or integer range, found `{}`",
                                        other.display_name()
                                    ),
                                ));
                                Type::Unknown
                            }
                        }
                    }
                };
                self.record_node_type(*span, &elem_ty);
                self.push_scope();
                self.check_bind_pattern(pattern, &elem_ty);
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
                if let Some((ty, mutable)) = self.lookup_var_at(name, target.span) {
                    self.record_node_type(target.span, &ty);
                    if !mutable {
                        self.diags.push(
                            Diagnostic::error(
                                "E0203",
                                "immutable-assign",
                                assign_span,
                                format!("cannot assign to immutable variable `{}`", name),
                            )
                            .with_hint(format!(
                                "declare `{}` with `let mut {} = ...`",
                                name, name
                            )),
                        );
                    }
                    ty
                } else {
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "undefined-variable",
                        target.span,
                        format!("undefined variable `{}`", name),
                    ));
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
                    Type::GenericStruct(sname, type_args) => {
                        if let Some(info) = self.checked.structs.get(sname) {
                            if let Some((_, fty)) = info.fields.iter().find(|(n, _)| n == name) {
                                let subst = Self::build_subst(&info.type_params, type_args);
                                Self::subst_type(fty, &subst)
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
                            format!(
                                "cannot assign to field `{}` of type `{}`",
                                name,
                                other.display_name()
                            ),
                        ));
                        Type::Unknown
                    }
                };
                self.record_node_type(target.span, &field_ty);
                field_ty
            }
            ExprKind::TupleIndex { base, index } => {
                let base_ty = self.check_assign_target(base, assign_span);
                let elem_ty = match &base_ty {
                    Type::Tuple(elems) => {
                        if let Some(t) = elems.get(*index) {
                            t.clone()
                        } else {
                            self.diags.push(Diagnostic::error(
                                "E0102",
                                "unknown-field",
                                target.span,
                                format!(
                                    "tuple `{}` has no index `.{}`",
                                    base_ty.display_name(),
                                    index
                                ),
                            ));
                            Type::Unknown
                        }
                    }
                    Type::Unknown => Type::Unknown,
                    other => {
                        self.diags.push(Diagnostic::error(
                            "E0204",
                            "invalid-assign-target",
                            target.span,
                            format!(
                                "cannot assign to tuple index `.{}` of type `{}`",
                                index,
                                other.display_name()
                            ),
                        ));
                        Type::Unknown
                    }
                };
                self.record_node_type(target.span, &elem_ty);
                elem_ty
            }
            ExprKind::Index { .. } | ExprKind::IndexMulti { .. } => {
                self.check_expr(target, None);
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "invalid-assign-target",
                    assign_span,
                    "cannot assign through indexing on this target",
                ));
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
                if let Some((_, mutable)) = self.lookup_var_at(name, expr.span) {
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
                            .with_hint(format!(
                                "declare `{}` with `let mut {} = ...`",
                                name, name
                            )),
                        );
                    }
                }
            }
            ExprKind::Field { base, .. } | ExprKind::TupleIndex { base, .. } => {
                self.verify_mutable_receiver(base, method);
            }
            _ => {
                self.diags.push(Diagnostic::error(
                    "E0203",
                    "immutable-assign",
                    expr.span,
                    format!(
                        "`.{}()` requires a mutable variable receiver (`let mut`)",
                        method
                    ),
                ));
            }
        }
    }

    fn check_assign_task_escape(
        &mut self,
        target: &Expr,
        val_ty: &Type,
        target_ty: &Type,
        span: Span,
    ) {
        if let Some(&entry_depth) = self.scope_depths.last() {
            if self.contains_task_type(val_ty) || self.contains_task_type(target_ty) {
                if let Some(root_depth) = self.root_var_scope_depth(target) {
                    if root_depth < entry_depth {
                        self.diags.push(
                            Diagnostic::error(
                                "E0405",
                                "task-escapes-scope",
                                span,
                                "cannot assign `Task[...]` to a variable declared outside `scope`",
                            )
                            .with_hint(
                                "call `.join()` inside `scope` and store the joined value instead",
                            ),
                        );
                    }
                }
            }
        }
    }

    fn check_index_assign(
        &mut self,
        target_span: Span,
        base: &Expr,
        indices: &[&Expr],
        is_multi: bool,
        value: &Expr,
        assign_span: Span,
    ) {
        let base_ty = self.check_expr(base, None);
        if base_ty == Type::Unknown {
            for idx in indices {
                self.check_expr(idx, None);
            }
            self.check_expr(value, None);
            self.record_node_type(target_span, &Type::Unknown);
            return;
        }

        if !is_multi && indices.len() == 1 {
            match &base_ty {
                Type::List(inner) => {
                    self.verify_mutable_receiver(base, "index_set");
                    let idx_ty = self.check_expr(indices[0], Some(&Type::Int));
                    self.expect_type(
                        &idx_ty,
                        &Type::Int,
                        indices[0].span,
                        "list index must have type `Int`",
                    );
                    self.record_node_type(target_span, inner);
                    let val_ty = self.check_expr(value, Some(inner));
                    self.expect_type(
                        &val_ty,
                        inner,
                        value.span,
                        "type mismatch in list index assignment",
                    );
                    self.check_assign_task_escape(base, &val_ty, inner, assign_span);
                    return;
                }
                Type::Map(k, v) => {
                    self.verify_mutable_receiver(base, "index_set");
                    let idx_ty = self.check_expr(indices[0], Some(k));
                    self.expect_type(&idx_ty, k, indices[0].span, "map key type mismatch");
                    self.record_node_type(target_span, v);
                    let val_ty = self.check_expr(value, Some(v));
                    self.expect_type(
                        &val_ty,
                        v,
                        value.span,
                        "type mismatch in map index assignment",
                    );
                    self.check_assign_task_escape(base, &val_ty, v, assign_span);
                    return;
                }
                _ => {}
            }
        }

        if let Some(tname) = Self::impl_target_name(&base_ty) {
            if self
                .checked
                .trait_impls
                .contains(&(tname.clone(), "IndexMut".to_string()))
            {
                let key = (tname.clone(), "index_set".to_string());
                if let Some(sig) = self.checked.methods.get(&key).cloned() {
                    self.verify_mutable_receiver(base, "index_set");
                    if sig.self_mode != Some(SelfMode::Mut) {
                        self.diags.push(Diagnostic::error(
                            "E0204",
                            "trait-method-mismatch",
                            target_span,
                            format!(
                                "`{}.index_set` must take `mut self` to implement `IndexMut`",
                                tname
                            ),
                        ));
                    }
                    let subst = self.build_method_subst(&key, &base_ty);
                    let list_int = Type::List(Box::new(Type::Int));
                    let first_param_is_list_int = sig.params.len() == 2
                        && Self::subst_type(&sig.params[0].1, &subst) == list_int;

                    let val_expected = if first_param_is_list_int {
                        if indices.len() == 1 {
                            let idx_ty = self.check_expr(indices[0], None);
                            if !self.types_compatible(&idx_ty, &list_int) {
                                self.expect_type(
                                    &idx_ty,
                                    &Type::Int,
                                    indices[0].span,
                                    "index must have type `Int`",
                                );
                            }
                        } else {
                            for idx in indices {
                                let idx_ty = self.check_expr(idx, Some(&Type::Int));
                                self.expect_type(
                                    &idx_ty,
                                    &Type::Int,
                                    idx.span,
                                    "index must have type `Int`",
                                );
                            }
                        }
                        Some(Self::subst_type(&sig.params[1].1, &subst))
                    } else if sig.params.len() == indices.len() + 1 {
                        for (idx, (pname, pty)) in indices.iter().zip(sig.params.iter()) {
                            let exp_p = Self::subst_type(pty, &subst);
                            let idx_ty = self.check_expr(idx, Some(&exp_p));
                            self.expect_type(
                                &idx_ty,
                                &exp_p,
                                idx.span,
                                &format!("argument `{}` to `{}` has wrong type", pname, sig.name),
                            );
                        }
                        Some(Self::subst_type(&sig.params[indices.len()].1, &subst))
                    } else {
                        for idx in indices {
                            self.check_expr(idx, None);
                        }
                        self.diags.push(Diagnostic::error(
                            "E0204",
                            "arity-mismatch",
                            target_span,
                            format!(
                                "`{}` expects {} argument(s), found {}",
                                sig.name,
                                sig.params.len(),
                                indices.len() + 1
                            ),
                        ));
                        None
                    };

                    let val_ty = self.check_expr(value, val_expected.as_ref());
                    if let Some(ref exp_v) = val_expected {
                        self.expect_type(
                            &val_ty,
                            exp_v,
                            value.span,
                            "type mismatch in index assignment",
                        );
                        self.record_node_type(target_span, exp_v);
                        self.check_assign_task_escape(base, &val_ty, exp_v, assign_span);
                    } else {
                        self.record_node_type(target_span, &Type::Unknown);
                    }

                    self.check_sig_effects(&sig, &subst, target_span, false);
                    self.record_method_target(target_span, &tname, "index_set");
                    return;
                }
            }
        }

        for idx in indices {
            self.check_expr(idx, None);
        }
        self.check_expr(value, None);
        self.record_node_type(target_span, &Type::Unknown);
        self.diags.push(Diagnostic::error(
            "E0204",
            "invalid-assign-target",
            assign_span,
            format!(
                "cannot assign through indexing on type `{}`",
                base_ty.display_name()
            ),
        ));
    }

    fn check_custom_index(
        &mut self,
        base_ty: &Type,
        indices: &[Expr],
        expr_span: Span,
        expected: Option<&Type>,
        in_error_handler: bool,
    ) -> Option<Type> {
        let tname = Self::impl_target_name(base_ty)?;
        if !self
            .checked
            .trait_impls
            .contains(&(tname.clone(), "Index".to_string()))
        {
            return None;
        }
        let key = (tname.clone(), "index".to_string());
        let sig = self.checked.methods.get(&key)?.clone();
        if sig.self_mode != Some(SelfMode::Borrow) {
            return None;
        }
        let subst = self.build_method_subst(&key, base_ty);
        let list_int = Type::List(Box::new(Type::Int));
        if sig.params.len() == 1 && Self::subst_type(&sig.params[0].1, &subst) == list_int {
            if indices.len() == 1 {
                let idx_ty = self.check_expr(&indices[0], None);
                if !self.types_compatible(&idx_ty, &list_int) {
                    self.expect_type(
                        &idx_ty,
                        &Type::Int,
                        indices[0].span,
                        "index must have type `Int`",
                    );
                }
            } else {
                for idx in indices {
                    let idx_ty = self.check_expr(idx, Some(&Type::Int));
                    self.expect_type(&idx_ty, &Type::Int, idx.span, "index must have type `Int`");
                }
            }
            self.check_sig_effects(&sig, &subst, expr_span, in_error_handler);
            self.record_method_target(expr_span, &tname, "index");
            Some(Self::subst_type(&sig.ret, &subst))
        } else {
            let ret = self.check_sig_call(
                &sig,
                &[],
                &subst,
                &[],
                indices,
                expr_span,
                expected,
                in_error_handler,
            );
            self.record_method_target(expr_span, &tname, "index");
            Some(ret)
        }
    }

    fn is_fstr_primitive(ty: &Type) -> bool {
        matches!(
            ty,
            Type::Str | Type::Int | Type::Int32 | Type::Byte | Type::Float | Type::Bool
        )
    }

    fn check_fstr_to_str(&mut self, ety: &Type, span: Span) -> bool {
        if let Type::TypeParam(tp_name) = ety {
            let bound = self
                .active_type_params
                .get(tp_name)
                .cloned()
                .flatten();
            if let Some(trait_name) = bound {
                if let Some(trait_info) = self.checked.traits.get(&trait_name).cloned() {
                    if let Some(sig) = trait_info.methods.iter().find(|m| {
                        m.name == "to_str"
                            && m.self_mode == Some(SelfMode::Borrow)
                            && m.params.is_empty()
                            && m.type_params.is_empty()
                            && m.ret == Type::Str
                    }) {
                        let mut subst = HashMap::new();
                        subst.insert("Self".into(), Type::TypeParam(tp_name.clone()));
                        self.check_sig_effects(sig, &subst, span, false);
                        return true;
                    }
                }
            }
            return false;
        }
        let Some(tname) = Self::impl_target_name(ety) else {
            return false;
        };
        let key = (tname, "to_str".to_string());
        if let Some(sig) = self.checked.methods.get(&key).cloned() {
            if sig.self_mode == Some(SelfMode::Borrow)
                && sig.params.is_empty()
                && sig.type_params.is_empty()
                && sig.ret == Type::Str
            {
                let subst = self.build_method_subst(&key, ety);
                self.check_sig_effects(&sig, &subst, span, false);
                return true;
            }
        }
        false
    }

    fn is_fstr_printable(&mut self, ety: &Type, span: Span) -> bool {
        if *ety == Type::Unknown || Self::is_fstr_primitive(ety) {
            true
        } else if matches!(ety, Type::Distinct(_)) {
            let base = self.checked.resolve_base_type(ety);
            Self::is_fstr_primitive(&base) || self.check_fstr_to_str(ety, span)
        } else if let Type::Tuple(elems) = ety {
            elems.iter().all(|el| self.is_fstr_printable(el, span))
        } else {
            self.check_fstr_to_str(ety, span)
        }
    }

    fn check_bind_pattern(&mut self, pat: &BindPattern, ty: &Type) {
        match pat {
            BindPattern::Wildcard(span) => {
                self.record_node_type(*span, ty);
            }
            BindPattern::Ident {
                name,
                mutable,
                span,
            } => {
                self.bind_var(name, ty.clone(), *mutable, *span);
                self.record_node_type(*span, ty);
            }
            BindPattern::Tuple { elems, span } => {
                self.record_node_type(*span, ty);
                match ty {
                    Type::Tuple(elem_tys) => {
                        if elems.len() != elem_tys.len() {
                            self.diags.push(Diagnostic::error(
                                "E0204",
                                "pattern-arity-mismatch",
                                *span,
                                format!(
                                    "tuple pattern has {} element(s), but value has type `{}` with {} element(s)",
                                    elems.len(),
                                    ty.display_name(),
                                    elem_tys.len()
                                ),
                            ));
                            for p in elems {
                                self.check_bind_pattern(p, &Type::Unknown);
                            }
                        } else {
                            for (p, t) in elems.iter().zip(elem_tys.iter()) {
                                self.check_bind_pattern(p, t);
                            }
                        }
                    }
                    Type::Unknown => {
                        for p in elems {
                            self.check_bind_pattern(p, &Type::Unknown);
                        }
                    }
                    other => {
                        self.diags.push(Diagnostic::error(
                            "E0204",
                            "type-mismatch",
                            *span,
                            format!(
                                "cannot destructure type `{}` as a tuple",
                                other.display_name()
                            ),
                        ));
                        for p in elems {
                            self.check_bind_pattern(p, &Type::Unknown);
                        }
                    }
                }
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
            ExprKind::FStr(parts) => {
                for part in parts {
                    if let FStrPart::Expr(e) = part {
                        let ety = self.check_expr(e, None);
                        let is_printable = self.is_fstr_printable(&ety, e.span);
                        if !is_printable {
                            self.diags.push(
                                Diagnostic::error(
                                    "E0204",
                                    "type-mismatch",
                                    e.span,
                                    format!(
                                        "cannot interpolate expression of type `{}` in f-string",
                                        ety.display_name()
                                    ),
                                )
                                .with_hint(
                                    "f-string expressions must be `Str`, `Int`, `Int32`, `Byte`, `Float`, `Bool`, a `distinct` alias of those, or implement `to_str(self) -> Str`",
                                ),
                            );
                        }
                    }
                }
                Type::Str
            }
            ExprKind::Unit => Type::Unit,

            ExprKind::Ident(name) => {
                if let Some((ty, _)) = self.lookup_var_at(name, expr.span) {
                    ty
                } else if name == "None" {
                    if let Some(Type::Option(inner)) = expected {
                        Type::Option(inner.clone())
                    } else {
                        Type::Option(Box::new(Type::Unknown))
                    }
                } else {
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "undefined-variable",
                        expr.span,
                        format!("undefined variable `{}`", name),
                    ));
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

            ExprKind::Tuple(elems) => {
                let expected_elems = match expected {
                    Some(Type::Tuple(etys)) if etys.len() == elems.len() => Some(etys.as_slice()),
                    _ => None,
                };
                let mut elem_tys = Vec::with_capacity(elems.len());
                for (i, el) in elems.iter().enumerate() {
                    let exp_el = expected_elems.and_then(|es| es.get(i));
                    elem_tys.push(self.check_expr(el, exp_el));
                }
                Type::Tuple(elem_tys)
            }

            ExprKind::Map(entries) => {
                let expected_kv = match expected {
                    Some(Type::Map(k, v)) => Some((k.as_ref(), v.as_ref())),
                    _ => None,
                };
                if entries.is_empty() {
                    if let Some((ek, ev)) = expected_kv {
                        Type::Map(Box::new(ek.clone()), Box::new(ev.clone()))
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                "E0204",
                                "cannot-infer-type",
                                expr.span,
                                "cannot infer type arguments for empty map literal `{:}`",
                            )
                            .with_hint(
                                "annotate `let m: Map[K, V] = {:}` or use `Map.new[K, V]()`",
                            ),
                        );
                        Type::Map(Box::new(Type::Unknown), Box::new(Type::Unknown))
                    }
                } else {
                    let (exp_k, exp_v) = match expected_kv {
                        Some((k, v)) => (Some(k), Some(v)),
                        None => (None, None),
                    };
                    let first_k = self.check_expr(&entries[0].0, exp_k);
                    let first_v = self.check_expr(&entries[0].1, exp_v);
                    let k_target = if let Some(ek) = exp_k {
                        self.expect_type(&first_k, ek, entries[0].0.span, "map key type mismatch");
                        ek.clone()
                    } else {
                        first_k
                    };
                    let v_target = if let Some(ev) = exp_v {
                        self.expect_type(&first_v, ev, entries[0].1.span, "map value type mismatch");
                        ev.clone()
                    } else {
                        first_v
                    };
                    for (k, v) in &entries[1..] {
                        let kt = self.check_expr(k, Some(&k_target));
                        self.expect_type(
                            &kt,
                            &k_target,
                            k.span,
                            "all keys in a map literal must have the same type",
                        );
                        let vt = self.check_expr(v, Some(&v_target));
                        self.expect_type(
                            &vt,
                            &v_target,
                            v.span,
                            "all values in a map literal must have the same type",
                        );
                    }
                    Type::Map(Box::new(k_target), Box::new(v_target))
                }
            }

            ExprKind::Set(elems) => {
                let expected_inner = match expected {
                    Some(Type::Set(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                if elems.is_empty() {
                    if let Some(inner) = expected_inner {
                        Type::Set(Box::new(inner.clone()))
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                "E0204",
                                "cannot-infer-type",
                                expr.span,
                                "cannot infer type argument for empty set literal `#{}`",
                            )
                            .with_hint(
                                "annotate `let s: Set[T] = #{}` or use `Set.new[T]()`",
                            ),
                        );
                        Type::Set(Box::new(Type::Unknown))
                    }
                } else {
                    let first_ty = self.check_expr(&elems[0], expected_inner);
                    let elem_target = if let Some(inner) = expected_inner {
                        self.expect_type(
                            &first_ty,
                            inner,
                            elems[0].span,
                            "set element type mismatch",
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
                            "all elements in a set literal must have the same type",
                        );
                    }
                    Type::Set(Box::new(elem_target))
                }
            }

            ExprKind::StructLit {
                name,
                type_args,
                fields,
            } => self.check_struct_lit(name, type_args, fields, expr.span, expected),

            ExprKind::Field { base, name } => self.check_field_expr(base, name, expr.span, expected),

            ExprKind::TupleIndex { base, index } => {
                let base_ty = self.check_expr(base, None);
                match &base_ty {
                    Type::Tuple(elems) => {
                        if let Some(t) = elems.get(*index) {
                            t.clone()
                        } else {
                            self.diags.push(Diagnostic::error(
                                "E0102",
                                "unknown-field",
                                expr.span,
                                format!(
                                    "tuple `{}` has no index `.{}` (arity is {})",
                                    base_ty.display_name(),
                                    index,
                                    elems.len()
                                ),
                            ));
                            Type::Unknown
                        }
                    }
                    Type::Unknown => Type::Unknown,
                    other => {
                        self.diags.push(Diagnostic::error(
                            "E0204",
                            "type-mismatch",
                            expr.span,
                            format!(
                                "cannot tuple-index `.{}` into type `{}`",
                                index,
                                other.display_name()
                            ),
                        ));
                        Type::Unknown
                    }
                }
            }

            ExprKind::Index { base, index } => {
                let base_ty = self.check_expr(base, None);
                match &base_ty {
                    Type::List(inner) => {
                        let idx_ty = self.check_expr(index, Some(&Type::Int));
                        self.expect_type(
                            &idx_ty,
                            &Type::Int,
                            index.span,
                            "list index must have type `Int`",
                        );
                        Type::Option(inner.clone())
                    }
                    Type::Map(k, v) => {
                        let idx_ty = self.check_expr(index, Some(k));
                        self.expect_type(&idx_ty, k, index.span, "map index key type mismatch");
                        Type::Option(v.clone())
                    }
                    Type::Str => {
                        let idx_ty = self.check_expr(index, Some(&Type::Int));
                        self.expect_type(
                            &idx_ty,
                            &Type::Int,
                            index.span,
                            "string index must have type `Int`",
                        );
                        Type::Option(Box::new(Type::Str))
                    }
                    Type::Unknown => {
                        self.check_expr(index, None);
                        Type::Option(Box::new(Type::Unknown))
                    }
                    other => {
                        if let Some(ret) = self.check_custom_index(
                            other,
                            std::slice::from_ref(index.as_ref()),
                            expr.span,
                            expected,
                            in_error_handler,
                        ) {
                            ret
                        } else {
                            self.check_expr(index, None);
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
            }

            ExprKind::IndexMulti { base, indices } => {
                let base_ty = self.check_expr(base, None);
                if base_ty == Type::Unknown {
                    self.check_args_fallback(indices);
                    Type::Unknown
                } else if let Some(ret) = self.check_custom_index(
                    &base_ty,
                    indices,
                    expr.span,
                    expected,
                    in_error_handler,
                ) {
                    ret
                } else {
                    self.check_args_fallback(indices);
                    self.diags.push(Diagnostic::error(
                        "E0204",
                        "type-mismatch",
                        expr.span,
                        format!(
                            "cannot multi-index into type `{}`",
                            base_ty.display_name()
                        ),
                    ));
                    Type::Unknown
                }
            }

            ExprKind::Slice {
                base,
                start,
                end,
                step,
            } => {
                let base_ty = self.check_expr(base, None);
                if let Some(s) = start {
                    let sty = self.check_expr(s, Some(&Type::Int));
                    self.expect_type(
                        &sty,
                        &Type::Int,
                        s.span,
                        "slice start index must have type `Int`",
                    );
                }
                if let Some(e) = end {
                    let ety = self.check_expr(e, Some(&Type::Int));
                    self.expect_type(
                        &ety,
                        &Type::Int,
                        e.span,
                        "slice end index must have type `Int`",
                    );
                }
                if let Some(st) = step {
                    let st_ty = self.check_expr(st, Some(&Type::Int));
                    self.expect_type(
                        &st_ty,
                        &Type::Int,
                        st.span,
                        "slice step must have type `Int`",
                    );
                    if Self::eval_const_int(st) == Some(0) {
                        self.diags.push(Diagnostic::error(
                            "E0303",
                            "zero-slice-step",
                            st.span,
                            "slice step cannot be zero",
                        ));
                    }
                }
                match &base_ty {
                    Type::Str => Type::Str,
                    Type::List(inner) => Type::List(inner.clone()),
                    Type::Unknown => Type::Unknown,
                    other => {
                        if step.is_some() {
                            self.diags.push(Diagnostic::error(
                                "E0204",
                                "type-mismatch",
                                expr.span,
                                format!(
                                    "custom slice step is not supported on type `{}`",
                                    other.display_name()
                                ),
                            ));
                            Type::Unknown
                        } else {
                            let mut handled = None;
                            if let Some(tname) = Self::impl_target_name(other) {
                                if self
                                    .checked
                                    .trait_impls
                                    .contains(&(tname.clone(), "Slice".to_string()))
                                {
                                    let key = (tname.clone(), "slice".to_string());
                                    if let Some(sig) = self.checked.methods.get(&key).cloned() {
                                        let opt_int = Type::Option(Box::new(Type::Int));
                                        if sig.self_mode == Some(SelfMode::Borrow)
                                            && sig.params.len() == 2
                                            && sig.params[0].1 == opt_int
                                            && sig.params[1].1 == opt_int
                                        {
                                            let subst = self.build_method_subst(&key, other);
                                            self.check_sig_effects(
                                                &sig,
                                                &subst,
                                                expr.span,
                                                in_error_handler,
                                            );
                                            self.record_method_target(expr.span, &tname, "slice");
                                            handled = Some(Self::subst_type(&sig.ret, &subst));
                                        } else {
                                            self.diags.push(Diagnostic::error(
                                                "E0204",
                                                "trait-method-mismatch",
                                                expr.span,
                                                format!(
                                                    "`{}.slice` must have signature `fn slice(self, start: Option[Int], end: Option[Int]) -> ...`",
                                                    tname
                                                ),
                                            ));
                                            handled = Some(Type::Unknown);
                                        }
                                    }
                                }
                            }
                            if let Some(ret) = handled {
                                ret
                            } else {
                                self.diags.push(Diagnostic::error(
                                    "E0204",
                                    "type-mismatch",
                                    expr.span,
                                    format!("cannot slice type `{}`", other.display_name()),
                                ));
                                Type::Unknown
                            }
                        }
                    }
                }
            }

            ExprKind::Call {
                callee,
                type_args,
                args,
            } => self.check_call_expr(callee, type_args, args, expr.span, expected, in_error_handler),

            ExprKind::Unary { op, expr: inner } => match op {
                UnaryOp::Neg => {
                    let inner_ty = self.check_expr(inner, expected);
                    match inner_ty {
                        Type::Int | Type::Int32 | Type::Float | Type::Unknown => inner_ty,
                        Type::Struct(_)
                        | Type::Enum(_)
                        | Type::GenericStruct(_, _)
                        | Type::GenericEnum(_, _) => {
                            let neg_ret = Self::impl_target_name(&inner_ty).and_then(|tname| {
                                if !self
                                    .checked
                                    .trait_impls
                                    .contains(&(tname.clone(), "Neg".to_string()))
                                {
                                    return None;
                                }
                                let key = (tname.clone(), "neg".to_string());
                                let sig = self.checked.methods.get(&key)?.clone();
                                if sig.self_mode != Some(SelfMode::Borrow) {
                                    return None;
                                }
                                let subst = self.build_method_subst(&key, &inner_ty);
                                let ret = self.check_sig_call(
                                    &sig,
                                    &[],
                                    &subst,
                                    &[],
                                    &[],
                                    expr.span,
                                    expected,
                                    in_error_handler,
                                );
                                self.record_method_target(expr.span, &tname, "neg");
                                Some(ret)
                            });
                            if let Some(ret) = neg_ret {
                                ret
                            } else {
                                self.diags.push(
                                    Diagnostic::error(
                                        "E0204",
                                        "type-mismatch",
                                        expr.span,
                                        format!(
                                            "cannot apply unary `-` to `{}`",
                                            inner_ty.display_name()
                                        ),
                                    )
                                    .with_hint(
                                        "unary `-` requires `Int`, `Int32`, `Float`, or `impl Neg`",
                                    ),
                                );
                                Type::Unknown
                            }
                        }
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
                                    "unary `-` requires `Int`, `Int32`, or `Float`"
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
                UnaryOp::BitNot => {
                    let inner_ty = self.check_expr(inner, expected);
                    match inner_ty {
                        Type::Int | Type::Int32 | Type::Byte | Type::Unknown => inner_ty,
                        other => {
                            self.diags.push(Diagnostic::error(
                                "E0204",
                                "type-mismatch",
                                expr.span,
                                format!(
                                    "cannot apply bitwise `~` to `{}`",
                                    other.display_name()
                                ),
                            ));
                            Type::Unknown
                        }
                    }
                }
            },

            ExprKind::Binary { op, left, right } => {
                self.check_binary_expr(*op, left, right, expr.span)
            }

            ExprKind::Try(inner) => {
                let (inner_ty, err_ty) = self.check_fallible_operand(inner, expected, "`?`");
                if let Some(e) = err_ty {
                    self.record_node_error(expr.span, &e);
                    if self
                        .checked
                        .node_errors
                        .get(&Self::span_key(inner.span))
                        .is_none()
                    {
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
                if self
                    .checked
                    .node_errors
                    .get(&Self::span_key(inner.span))
                    .is_none()
                {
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
                let (h_ty, h_out) =
                    self.check_block_inner(handler, handler_expected.as_ref(), false);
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

            ExprKind::NullCoalesce {
                expr: inner,
                fallback,
            } => {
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

            ExprKind::Scope { body } => {
                self.checked.needs_pthread = true;
                let entry_depth = self.scopes.len();
                self.scope_depths.push(entry_depth);
                let (body_ty, body_out) = self.check_block(body, expected);
                self.scope_depths.pop();
                outcome.diverges = body_out.diverges;
                if !body_out.diverges && self.contains_task_type(&body_ty) {
                    self.diags.push(
                        Diagnostic::error(
                            "E0405",
                            "task-escapes-scope",
                            expr.span,
                            "cannot return `Task[...]` from `scope` block",
                        )
                        .with_hint("call `.join()` on spawned tasks before exiting `scope`"),
                    );
                }
                body_ty
            }

            ExprKind::Spawn { expr: inner } => {
                self.checked.needs_pthread = true;
                if self.scope_depths.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            "E0404",
                            "spawn-outside-scope",
                            expr.span,
                            "`spawn` can only be used inside a `scope { ... }` block",
                        )
                        .with_hint("wrap the concurrent work in `scope { ... }`"),
                    );
                }
                let inner_exp = match expected {
                    Some(Type::Task(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let inner_ty = self.check_expr(inner, inner_exp);
                Type::Task(Box::new(inner_ty))
            }

            ExprKind::Closure {
                params,
                ret_type,
                body,
            } => self.check_closure_expr(params, ret_type, body, expr.span, expected),

            ExprKind::Block(block) => {
                let (ty, b_out) = self.check_block(block, expected);
                outcome.diverges = b_out.diverges;
                ty
            }
        };

        self.record_node_type(expr.span, &ty);
        (ty, outcome)
    }

    fn check_closure_expr(
        &mut self,
        params: &[ClosureParam],
        ret_type: &Option<TypeExpr>,
        body: &Expr,
        closure_span: Span,
        expected: Option<&Type>,
    ) -> Type {
        let (exp_params_opt, exp_ret_opt) = match expected {
            Some(Type::Fn { params: ep, ret: er }) => (Some(ep.as_slice()), Some(er.as_ref())),
            _ => (None, None),
        };

        let mut param_types = Vec::with_capacity(params.len());
        for (i, p) in params.iter().enumerate() {
            let p_ty = if let Some(te) = &p.ty {
                let t = self.resolve_type_expr(te);
                self.flush_bound_checks();
                t
            } else if let Some(ep) = exp_params_opt {
                if ep.len() == params.len() && ep[i] != Type::Unknown {
                    ep[i].clone()
                } else {
                    if ep.len() == params.len() {
                        self.diags.push(
                            Diagnostic::error(
                                "E0204",
                                "cannot-infer-type",
                                p.span,
                                format!("cannot infer type of closure parameter `{}`", p.name),
                            )
                            .with_hint(format!(
                                "add a type annotation, e.g. `|{}: Int| ...`",
                                p.name
                            )),
                        );
                    }
                    Type::Unknown
                }
            } else {
                self.diags.push(
                    Diagnostic::error(
                        "E0204",
                        "cannot-infer-type",
                        p.span,
                        format!("cannot infer type of closure parameter `{}`", p.name),
                    )
                    .with_hint(format!(
                        "add a type annotation, e.g. `|{}: Int| ...`",
                        p.name
                    )),
                );
                Type::Unknown
            };
            self.record_node_type(p.span, &p_ty);
            param_types.push(p_ty);
        }

        let (annot_ret, infer_ret, body_expected) = match ret_type {
            Some(te) => {
                let rt = self.resolve_type_expr(te);
                self.flush_bound_checks();
                (Some(rt.clone()), false, Some(rt))
            }
            None => match exp_ret_opt {
                Some(er) if *er != Type::Unknown => (None, false, Some(er.clone())),
                _ => (None, true, None),
            },
        };

        let saved_fn_ret = std::mem::replace(
            &mut self.fn_ret_type,
            body_expected.clone().unwrap_or(Type::Unknown),
        );
        let saved_fn_err = self.fn_err_type.take();
        let saved_loop_depth = std::mem::replace(&mut self.loop_depth, 0);
        let saved_scope_depths = std::mem::take(&mut self.scope_depths);

        let base_scope_idx = self.scopes.len();
        self.closure_stack.push(ClosureContext {
            base_scope_idx,
            captures: Vec::new(),
            captured_names: HashSet::new(),
            rejected_muts: HashSet::new(),
            infer_ret,
        });
        self.push_scope();

        let mut seen_params = HashSet::new();
        for (p, p_ty) in params.iter().zip(param_types.iter()) {
            if p.name != "_" && !seen_params.insert(p.name.clone()) {
                self.diags.push(
                    Diagnostic::error(
                        "E0101",
                        "duplicate-symbol",
                        p.span,
                        format!("duplicate parameter `{}` in closure", p.name),
                    )
                    .with_hint("each closure parameter must have a unique name"),
                );
                continue;
            }
            self.bind_var_with_kind(&p.name, p_ty.clone(), false, p.span, true);
        }

        let (body_ty, body_out) =
            self.check_expr_with_outcome(body, body_expected.as_ref(), false);

        self.pop_scope();
        let ctx = self.closure_stack.pop().unwrap();
        self.checked
            .closure_captures
            .insert(Self::span_key(closure_span), ctx.captures);

        let inferred_from_returns = std::mem::replace(&mut self.fn_ret_type, saved_fn_ret);
        self.fn_err_type = saved_fn_err;
        self.loop_depth = saved_loop_depth;
        self.scope_depths = saved_scope_depths;

        let final_ret = if let Some(rt) = annot_ret {
            if !body_out.diverges {
                self.expect_type(
                    &body_ty,
                    &rt,
                    body.span,
                    "closure body type does not match declared return type",
                );
            }
            if rt != Type::Unknown {
                rt
            } else {
                body_ty
            }
        } else if let Some(exp_r) = body_expected {
            if !body_out.diverges {
                self.expect_type(
                    &body_ty,
                    &exp_r,
                    body.span,
                    "closure body type does not match expected return type",
                );
            }
            exp_r
        } else if body_out.diverges {
            if inferred_from_returns != Type::Unknown {
                inferred_from_returns
            } else {
                Type::Unit
            }
        } else if inferred_from_returns != Type::Unknown {
            self.expect_type(
                &body_ty,
                &inferred_from_returns,
                body.span,
                "closure body type does not match `return` type",
            );
            inferred_from_returns
        } else {
            body_ty
        };

        Type::Fn {
            params: param_types,
            ret: Box::new(final_ret),
        }
    }

    fn check_struct_lit(
        &mut self,
        name: &str,
        type_args: &[TypeExpr],
        fields: &[(String, Expr)],
        expr_span: Span,
        expected: Option<&Type>,
    ) -> Type {
        let Some(info) = self.checked.structs.get(name).cloned() else {
            for (_, fexpr) in fields {
                self.check_expr(fexpr, None);
            }
            self.diags.push(Diagnostic::error(
                "E0102",
                "undefined-type",
                expr_span,
                format!("unknown struct `{}`", name),
            ));
            return Type::Unknown;
        };

        let (subst, concrete_args) = if info.type_params.is_empty() {
            if !type_args.is_empty() {
                self.expect_type_arity(name, 0, type_args.len(), expr_span);
            }
            (HashMap::new(), Vec::new())
        } else if !type_args.is_empty() {
            let mut resolved = Vec::new();
            if self.expect_type_arity(name, info.type_params.len(), type_args.len(), expr_span) {
                for ta in type_args {
                    resolved.push(self.resolve_type_expr(ta));
                }
                self.flush_bound_checks();
                self.check_trait_bounds(&info.type_params, &resolved, expr_span);
                self.record_generic_call(expr_span, resolved.clone());
            } else {
                resolved = vec![Type::Unknown; info.type_params.len()];
            }
            let subst = Self::build_subst(&info.type_params, &resolved);
            (subst, resolved)
        } else {
            // Infer type arguments from fields & expected
            let mut subst = HashMap::new();
            if let Some(Type::GenericStruct(en, eargs)) = expected {
                if en == name && eargs.len() == info.type_params.len() {
                    for ((tp, _), ea) in info.type_params.iter().zip(eargs.iter()) {
                        if *ea != Type::Unknown {
                            subst.insert(tp.clone(), ea.clone());
                        }
                    }
                }
            }

            let mut checked_vals: HashMap<String, (Span, Type)> = HashMap::new();
            for (fname, fexpr) in fields {
                if checked_vals.contains_key(fname) {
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
                    let partial_exp = Self::subst_type(decl_ty, &subst);
                    let hint = if Self::has_unresolved_type_param(&partial_exp) {
                        None
                    } else {
                        Some(&partial_exp)
                    };
                    let val_ty = self.check_expr(fexpr, hint);
                    self.unify_type(decl_ty, &val_ty, &mut subst);
                    checked_vals.insert(fname.clone(), (fexpr.span, val_ty));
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

            let mut concrete = Vec::with_capacity(info.type_params.len());
            for (tp, _) in &info.type_params {
                if let Some(t) = subst.get(tp) {
                    concrete.push(t.clone());
                } else {
                    self.diags.push(Diagnostic::error(
                        "E0204",
                        "cannot-infer-type",
                        expr_span,
                        format!(
                            "cannot infer type argument `{}` for struct `{}`",
                            tp, name
                        ),
                    ));
                    concrete.push(Type::Unknown);
                }
            }
            self.check_trait_bounds(&info.type_params, &concrete, expr_span);
            self.record_generic_call(expr_span, concrete.clone());

            let full_subst = Self::build_subst(&info.type_params, &concrete);
            for (fname, _fexpr) in fields {
                if let (Some((_, decl_ty)), Some((fspan, val_ty))) = (
                    info.fields.iter().find(|(n, _)| n == fname),
                    checked_vals.get(fname),
                ) {
                    let expected_ty = Self::subst_type(decl_ty, &full_subst);
                    self.expect_type(
                        val_ty,
                        &expected_ty,
                        *fspan,
                        &format!("field `{}.{}` type mismatch", name, fname),
                    );
                }
            }

            let missing: Vec<&str> = info
                .fields
                .iter()
                .filter(|(n, _)| !checked_vals.contains_key(n))
                .map(|(n, _)| n.as_str())
                .collect();
            if !missing.is_empty() {
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "missing-struct-fields",
                    expr_span,
                    format!(
                        "missing field(s) in `{}` literal: {}",
                        name,
                        missing.join(", ")
                    ),
                ));
            }

            return Type::GenericStruct(name.to_string(), concrete);
        };

        let mut provided = HashSet::new();
        for (fname, fexpr) in fields {
            if !provided.insert(fname.clone()) {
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
                let expected_ty = Self::subst_type(decl_ty, &subst);
                let val_ty = self.check_expr(fexpr, Some(&expected_ty));
                self.expect_type(
                    &val_ty,
                    &expected_ty,
                    fexpr.span,
                    &format!("field `{}.{}` type mismatch", name, fname),
                );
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
            .filter(|(n, _)| !provided.contains(n))
            .map(|(n, _)| n.as_str())
            .collect();
        if !missing.is_empty() {
            self.diags.push(Diagnostic::error(
                "E0204",
                "missing-struct-fields",
                expr_span,
                format!(
                    "missing field(s) in `{}` literal: {}",
                    name,
                    missing.join(", ")
                ),
            ));
        }

        if info.type_params.is_empty() {
            Type::Struct(name.to_string())
        } else {
            Type::GenericStruct(name.to_string(), concrete_args)
        }
    }

    fn check_fallible_operand(
        &mut self,
        inner: &Expr,
        expected: Option<&Type>,
        op_name: &str,
    ) -> (Type, Option<Type>) {
        // Check inner with in_error_handler = true so a naked fallible call doesn't emit E0403.
        let expected_res =
            expected.map(|t| Type::Result(Box::new(t.clone()), Box::new(Type::Unknown)));
        let (ty, _) = self.check_expr_with_outcome(inner, expected_res.as_ref(), true);

        if let Some(call_err) = self
            .checked
            .node_errors
            .get(&Self::span_key(inner.span))
            .cloned()
        {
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
        if self
            .checked
            .node_errors
            .contains_key(&Self::span_key(inner.span))
        {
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
                    let ety = if info.type_params.is_empty() {
                        Type::Enum(ident.clone())
                    } else {
                        let resolved_args = match expected {
                            Some(Type::GenericEnum(en, args))
                                if en == ident && args.len() == info.type_params.len() =>
                            {
                                args.clone()
                            }
                            _ => vec![Type::Unknown; info.type_params.len()],
                        };
                        Type::GenericEnum(ident.clone(), resolved_args)
                    };
                    self.record_node_type(base.span, &ety);
                    return self.check_unit_variant(&info, ident, name, span, ety);
                }
                if let Some(info) = self.checked.errors.get(ident).cloned() {
                    let ety = Type::Error(ident.clone());
                    self.record_node_type(base.span, &ety);
                    return self.check_unit_variant(&info, ident, name, span, ety);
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
            Type::GenericStruct(sname, type_args) => {
                if let Some(info) = self.checked.structs.get(sname) {
                    if let Some((_, fty)) = info.fields.iter().find(|(n, _)| n == name) {
                        let subst = Self::build_subst(&info.type_params, type_args);
                        Self::subst_type(fty, &subst)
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
                    self.diags.push(Diagnostic::error(
                        "E0204",
                        "unknown-field",
                        span,
                        format!(
                            "distinct type `{}` has no field `{}` (use `.value` to unwrap)",
                            dname, name
                        ),
                    ));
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
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "variant-arity-mismatch",
                    span,
                    format!(
                        "variant `{}.{}` expects {} argument(s)",
                        type_name,
                        variant_name,
                        v.fields.len()
                    ),
                ));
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
        type_args: &[TypeExpr],
        args: &[Expr],
        call_span: Span,
        expected: Option<&Type>,
        in_error_handler: bool,
    ) -> Type {
        match &callee.kind {
            ExprKind::Ident(name) => {
                let ret_ty = match name.as_str() {
                    "assert" => {
                        if !type_args.is_empty() {
                            self.expect_type_arity("assert", 0, type_args.len(), call_span);
                        }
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
                        if !type_args.is_empty() {
                            self.expect_type_arity("assert_eq", 0, type_args.len(), call_span);
                        }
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
                    "Int32" => {
                        if !type_args.is_empty() {
                            self.expect_type_arity("Int32", 0, type_args.len(), call_span);
                        }
                        self.check_int32_literal_ctor(args, call_span)
                    }
                    "Byte" => {
                        if !type_args.is_empty() {
                            self.expect_type_arity("Byte", 0, type_args.len(), call_span);
                        }
                        self.check_byte_literal_ctor(args, call_span)
                    }
                    "Some" => {
                        if !type_args.is_empty() {
                            self.expect_type_arity("Some", 0, type_args.len(), call_span);
                        }
                        let inner_exp = match expected {
                            Some(Type::Option(inner)) => Some(inner.as_ref()),
                            _ => None,
                        };
                        if self.expect_arg_count("Some", 1, args.len(), call_span) {
                            let t = self.check_expr(&args[0], inner_exp);
                            if let Some(exp) = inner_exp {
                                self.expect_type(
                                    &t,
                                    exp,
                                    args[0].span,
                                    "`Some` payload type mismatch",
                                );
                                Type::Option(Box::new(exp.clone()))
                            } else {
                                Type::Option(Box::new(t))
                            }
                        } else {
                            self.check_args_fallback(args);
                            Type::Option(Box::new(Type::Unknown))
                        }
                    }
                    "Ok" => {
                        if !type_args.is_empty() {
                            self.expect_type_arity("Ok", 0, type_args.len(), call_span);
                        }
                        self.check_result_ctor("Ok", true, args, call_span, expected)
                    }
                    "Err" => {
                        if !type_args.is_empty() {
                            self.expect_type_arity("Err", 0, type_args.len(), call_span);
                        }
                        self.check_result_ctor("Err", false, args, call_span, expected)
                    }
                    _ if self.checked.type_aliases.contains_key(name) => {
                        if !type_args.is_empty() {
                            self.expect_type_arity(name, 0, type_args.len(), call_span);
                        }
                        self.check_refined_constructor(name, args, call_span)
                    }
                    _ if self.is_var_in_scope(name) => {
                        let (var_ty, _) = self.lookup_var_at(name, callee.span).unwrap();
                        self.record_node_type(callee.span, &var_ty);
                        return self.check_fn_value_call(
                            &var_ty,
                            callee.span,
                            type_args,
                            args,
                            call_span,
                        );
                    }
                    _ if self.checked.functions.contains_key(name) => {
                        let sig = self.checked.functions.get(name).unwrap().clone();
                        self.check_sig_call(
                            &sig,
                            &[],
                            &HashMap::new(),
                            type_args,
                            args,
                            call_span,
                            expected,
                            in_error_handler,
                        )
                    }
                    _ if self.checked.extern_fns.contains_key(name) => {
                        let sig = self.checked.extern_fns.get(name).unwrap().clone();
                        if !type_args.is_empty() {
                            self.expect_type_arity(&sig.name, 0, type_args.len(), call_span);
                        }
                        self.require_capability(
                            "Ffi",
                            call_span,
                            &format!("calling extern function `{}` requires capability `Ffi`", sig.name),
                        );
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
                        sig.ret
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
                // Static namespace / type / enum / error / associated function calls
                if let ExprKind::Ident(ns) = &base.kind {
                    if !self.is_var_in_scope(ns) {
                        if let Some(ty) = self.try_check_static_call(
                            ns,
                            base.span,
                            method,
                            type_args,
                            args,
                            call_span,
                            expected,
                            in_error_handler,
                        ) {
                            self.record_node_type(callee.span, &ty);
                            return ty;
                        }
                    }
                }

                // Value method call
                let base_ty = self.check_expr(base, None);
                let ret_ty = self.check_method_call(
                    base,
                    &base_ty,
                    method,
                    type_args,
                    args,
                    call_span,
                    expected,
                    in_error_handler,
                );
                self.record_node_type(callee.span, &ret_ty);
                ret_ty
            }

            _ => {
                let callee_ty = self.check_expr(callee, None);
                self.check_fn_value_call(&callee_ty, callee.span, type_args, args, call_span)
            }
        }
    }

    fn check_fn_value_call(
        &mut self,
        callee_ty: &Type,
        callee_span: Span,
        type_args: &[TypeExpr],
        args: &[Expr],
        call_span: Span,
    ) -> Type {
        match callee_ty {
            Type::Fn { params, ret } => {
                if !type_args.is_empty() {
                    self.expect_type_arity("function", 0, type_args.len(), call_span);
                }
                if self.expect_arg_count("function", params.len(), args.len(), call_span) {
                    for (i, (arg, pty)) in args.iter().zip(params.iter()).enumerate() {
                        let arg_ty = self.check_expr(arg, Some(pty));
                        self.expect_type(
                            &arg_ty,
                            pty,
                            arg.span,
                            &format!("argument {} to function value has wrong type", i + 1),
                        );
                    }
                } else {
                    self.check_args_fallback(args);
                }
                ret.as_ref().clone()
            }
            Type::Unknown => {
                self.check_args_fallback(args);
                Type::Unknown
            }
            other => {
                self.check_args_fallback(args);
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "not-callable",
                    callee_span,
                    format!("expression of type `{}` is not callable", other.display_name()),
                ));
                Type::Unknown
            }
        }
    }

    fn check_int32_literal_ctor(&mut self, args: &[Expr], call_span: Span) -> Type {
        if !self.expect_arg_count("Int32", 1, args.len(), call_span) {
            self.check_args_fallback(args);
            return Type::Int32;
        }
        let arg = &args[0];
        let arg_ty = self.check_expr(arg, Some(&Type::Int));
        if !self.types_compatible(&arg_ty, &Type::Int) {
            self.diags.push(Diagnostic::error(
                "E0204",
                "type-mismatch",
                arg.span,
                format!(
                    "`Int32` constructor expects an `Int` literal, found `{}`",
                    arg_ty.display_name()
                ),
            ));
            return Type::Int32;
        }
        if let Some(val) = Self::eval_const_int(arg) {
            if !(-2_147_483_648i64..=2_147_483_647i64).contains(&val) {
                self.diags.push(
                    Diagnostic::error(
                        "E0301",
                        "refinement-failed",
                        call_span,
                        format!(
                            "compile-time check failed: `{}` is outside `Int32` range `-2147483648..=2147483647`",
                            val
                        ),
                    )
                    .with_hint("`Int32` requires a value in `-2147483648..=2147483647`"),
                );
            }
        } else {
            self.diags.push(
                Diagnostic::error(
                    "E0302",
                    "runtime-refinement-requires-parse",
                    call_span,
                    "cannot construct `Int32` from non-literal expression",
                )
                .with_hint("use `Int32.from_int(x)` or `Int32.parse(s)`")
                .with_fix("Int32.from_int(...)"),
            );
        }
        Type::Int32
    }

    fn check_byte_literal_ctor(&mut self, args: &[Expr], call_span: Span) -> Type {
        if !self.expect_arg_count("Byte", 1, args.len(), call_span) {
            self.check_args_fallback(args);
            return Type::Byte;
        }
        let arg = &args[0];
        let arg_ty = self.check_expr(arg, Some(&Type::Int));
        if !self.types_compatible(&arg_ty, &Type::Int) {
            self.diags.push(Diagnostic::error(
                "E0204",
                "type-mismatch",
                arg.span,
                format!(
                    "`Byte` constructor expects an `Int` literal, found `{}`",
                    arg_ty.display_name()
                ),
            ));
            return Type::Byte;
        }
        if let Some(val) = Self::eval_const_int(arg) {
            if !(0i64..=255i64).contains(&val) {
                self.diags.push(
                    Diagnostic::error(
                        "E0301",
                        "refinement-failed",
                        call_span,
                        format!(
                            "compile-time check failed: `{}` is outside `Byte` range `0..=255`",
                            val
                        ),
                    )
                    .with_hint("`Byte` requires a value in `0..=255`"),
                );
            }
        } else {
            self.diags.push(
                Diagnostic::error(
                    "E0302",
                    "runtime-refinement-requires-parse",
                    call_span,
                    "cannot construct `Byte` from non-literal expression",
                )
                .with_hint("use `Byte.from_int(x)`")
                .with_fix("Byte.from_int(...)"),
            );
        }
        Type::Byte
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

    #[allow(clippy::too_many_arguments)]
    fn check_sig_call(
        &mut self,
        sig: &FnSig,
        extra_type_params: &[(String, Option<String>)],
        initial_subst: &HashMap<String, Type>,
        type_args: &[TypeExpr],
        args: &[Expr],
        call_span: Span,
        expected: Option<&Type>,
        in_error_handler: bool,
    ) -> Type {
        let mut combined_tps = Vec::with_capacity(extra_type_params.len() + sig.type_params.len());
        combined_tps.extend(extra_type_params.iter().cloned());
        combined_tps.extend(sig.type_params.iter().cloned());

        let mut subst = initial_subst.clone();

        if combined_tps.is_empty() {
            if !type_args.is_empty() {
                self.expect_type_arity(&sig.name, 0, type_args.len(), call_span);
            }
            if self.expect_arg_count(&sig.name, sig.params.len(), args.len(), call_span) {
                for (arg, (pname, pty)) in args.iter().zip(sig.params.iter()) {
                    let expected_p = Self::subst_type(pty, &subst);
                    let arg_ty = self.check_expr(arg, Some(&expected_p));
                    self.expect_type(
                        &arg_ty,
                        &expected_p,
                        arg.span,
                        &format!("argument `{}` to `{}` has wrong type", pname, sig.name),
                    );
                }
            } else {
                self.check_args_fallback(args);
            }
        } else if !type_args.is_empty() {
            let mut concrete_args = Vec::new();
            if self.expect_type_arity(&sig.name, combined_tps.len(), type_args.len(), call_span) {
                for ta in type_args {
                    concrete_args.push(self.resolve_type_expr(ta));
                }
                self.flush_bound_checks();
                self.check_trait_bounds(&combined_tps, &concrete_args, call_span);
                self.record_generic_call(call_span, concrete_args.clone());
            } else {
                concrete_args = vec![Type::Unknown; combined_tps.len()];
            }
            for ((tp, _), ct) in combined_tps.iter().zip(concrete_args.iter()) {
                subst.insert(tp.clone(), ct.clone());
            }
            if self.expect_arg_count(&sig.name, sig.params.len(), args.len(), call_span) {
                for (arg, (pname, pty)) in args.iter().zip(sig.params.iter()) {
                    let expected_p = Self::subst_type(pty, &subst);
                    let arg_ty = self.check_expr(arg, Some(&expected_p));
                    self.expect_type(
                        &arg_ty,
                        &expected_p,
                        arg.span,
                        &format!("argument `{}` to `{}` has wrong type", pname, sig.name),
                    );
                }
            } else {
                self.check_args_fallback(args);
            }
        } else {
            // Infer type arguments from args & expected return type
            let mut arg_types = Vec::new();
            let arity_ok = self.expect_arg_count(&sig.name, sig.params.len(), args.len(), call_span);
            if arity_ok {
                for (arg, (_, pty)) in args.iter().zip(sig.params.iter()) {
                    let partial_p = Self::subst_type(pty, &subst);
                    let hint = if Self::has_unresolved_type_param(&partial_p) {
                        None
                    } else {
                        Some(&partial_p)
                    };
                    let arg_ty = self.check_expr(arg, hint);
                    self.unify_type(pty, &arg_ty, &mut subst);
                    arg_types.push(arg_ty);
                }
            } else {
                self.check_args_fallback(args);
            }

            if let Some(exp_ret) = expected {
                self.unify_type(&sig.ret, exp_ret, &mut subst);
            }

            let mut concrete_args = Vec::with_capacity(combined_tps.len());
            for (tp, _) in &combined_tps {
                if let Some(t) = subst.get(tp) {
                    concrete_args.push(t.clone());
                } else {
                    self.diags.push(Diagnostic::error(
                        "E0204",
                        "cannot-infer-type",
                        call_span,
                        format!(
                            "cannot infer type argument `{}` for `{}`",
                            tp, sig.name
                        ),
                    ));
                    concrete_args.push(Type::Unknown);
                }
            }

            self.check_trait_bounds(&combined_tps, &concrete_args, call_span);
            self.record_generic_call(call_span, concrete_args.clone());

            for ((tp, _), ct) in combined_tps.iter().zip(concrete_args.iter()) {
                subst.insert(tp.clone(), ct.clone());
            }

            if arity_ok {
                for ((arg, (pname, pty)), arg_ty) in
                    args.iter().zip(sig.params.iter()).zip(arg_types.iter())
                {
                    let expected_p = Self::subst_type(pty, &subst);
                    self.expect_type(
                        arg_ty,
                        &expected_p,
                        arg.span,
                        &format!("argument `{}` to `{}` has wrong type", pname, sig.name),
                    );
                }
            }
        }

        self.check_sig_effects(sig, &subst, call_span, in_error_handler);

        Self::subst_type(&sig.ret, &subst)
    }

    fn check_sig_effects(
        &mut self,
        sig: &FnSig,
        subst: &HashMap<String, Type>,
        call_span: Span,
        in_error_handler: bool,
    ) {
        for cap in &sig.uses {
            self.require_capability(
                cap,
                call_span,
                &format!("calling `{}` requires capability `{}`", sig.name, cap),
            );
        }

        if let Some(err_ty) = &sig.err {
            let resolved_err = Self::subst_type(err_ty, subst);
            self.record_node_error(call_span, &resolved_err);
            if !in_error_handler {
                self.diags.push(
                    Diagnostic::error(
                        "E0403",
                        "unhandled-fallible-call",
                        call_span,
                        format!(
                            "unhandled fallible call to `{}` (can fail with `{}`)",
                            sig.name,
                            resolved_err.display_name()
                        ),
                    )
                    .with_hint("use `?` to propagate, `catch e { ... }` to handle, or `?? fallback`"),
                );
            }
        }
    }

    fn build_method_subst(&self, key: &(String, String), base_ty: &Type) -> HashMap<String, Type> {
        let mut subst = HashMap::new();
        if let Some((_, target_ty)) = self.method_impl_info.get(key).cloned() {
            self.unify_type(&target_ty, base_ty, &mut subst);
        }
        subst.insert("Self".into(), base_ty.clone());
        subst
    }

    #[allow(clippy::too_many_arguments)]
    fn try_check_static_call(
        &mut self,
        ns: &str,
        ns_span: Span,
        method: &str,
        type_args: &[TypeExpr],
        args: &[Expr],
        call_span: Span,
        expected: Option<&Type>,
        in_error_handler: bool,
    ) -> Option<Type> {
        match ns {
            "Io" => {
                self.record_node_type(ns_span, &Type::Unit);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Io.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "println" | "print" | "eprintln" => {
                        self.require_capability(
                            "Io",
                            call_span,
                            &format!("`Io.{}` requires capability `Io`", method),
                        );
                        if self.expect_arg_count(&format!("Io.{}", method), 1, args.len(), call_span)
                        {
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
                    "read_line" => {
                        self.require_capability(
                            "Io",
                            call_span,
                            "`Io.read_line` requires capability `Io`",
                        );
                        if !self.expect_arg_count("Io.read_line", 0, args.len(), call_span) {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Option(Box::new(Type::Str)))
                    }
                    "flush" => {
                        self.require_capability("Io", call_span, "`Io.flush` requires capability `Io`");
                        if !self.expect_arg_count("Io.flush", 0, args.len(), call_span) {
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
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Clock.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "now_ms" => {
                        self.require_capability(
                            "Clock",
                            call_span,
                            "`Clock.now_ms` requires capability `Clock`",
                        );
                        if !self.expect_arg_count("Clock.now_ms", 0, args.len(), call_span) {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Int)
                    }
                    "format_utc" | "format_local" => {
                        self.require_capability(
                            "Clock",
                            call_span,
                            &format!("`Clock.{}` requires capability `Clock`", method),
                        );
                        self.check_expected_args(
                            &format!("Clock.{}", method),
                            &[("timestamp", Type::Int)],
                            args,
                            call_span,
                        );
                        Some(Type::Str)
                    }
                    "sleep_ms" => {
                        self.require_capability(
                            "Clock",
                            call_span,
                            "`Clock.sleep_ms` requires capability `Clock`",
                        );
                        self.check_expected_args(
                            "Clock.sleep_ms",
                            &[("duration", Type::Int)],
                            args,
                            call_span,
                        );
                        Some(Type::Unit)
                    }
                    _ => {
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
            }

            "Env" => {
                self.record_node_type(ns_span, &Type::Unit);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Env.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "get" => {
                        self.require_capability(
                            "Env",
                            call_span,
                            "`Env.get` requires capability `Env`",
                        );
                        if self.expect_arg_count("Env.get", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                "`Env.get` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Option(Box::new(Type::Str)))
                    }
                    "args" => {
                        self.require_capability(
                            "Env",
                            call_span,
                            "`Env.args` requires capability `Env`",
                        );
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
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Fs.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "read_to_str" => {
                        self.require_capability(
                            "Fs",
                            call_span,
                            "`Fs.read_to_str` requires capability `Fs`",
                        );
                        if self.expect_arg_count("Fs.read_to_str", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                "`Fs.read_to_str` expects path `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::Str), Box::new(Type::Str)))
                    }
                    "write_str" => {
                        self.require_capability(
                            "Fs",
                            call_span,
                            "`Fs.write_str` requires capability `Fs`",
                        );
                        if self.expect_arg_count("Fs.write_str", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &t0,
                                &Type::Str,
                                args[0].span,
                                "`Fs.write_str` expects path `Str`",
                            );
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(
                                &t1,
                                &Type::Str,
                                args[1].span,
                                "`Fs.write_str` expects content `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::Unit), Box::new(Type::Str)))
                    }
                    "exists" => {
                        self.require_capability(
                            "Fs",
                            call_span,
                            "`Fs.exists` requires capability `Fs`",
                        );
                        if self.expect_arg_count("Fs.exists", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                "`Fs.exists` expects path `Str`",
                            );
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

            "Net" => {
                self.record_node_type(ns_span, &Type::Unit);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Net.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "http_get" => {
                        self.require_capability(
                            "Net",
                            call_span,
                            "`Net.http_get` requires capability `Net`",
                        );
                        self.checked.needs_tls = true;
                        if self.expect_arg_count("Net.http_get", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                "`Net.http_get` expects URL `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::Str), Box::new(Type::Str)))
                    }
                    "http_post" => {
                        self.require_capability(
                            "Net",
                            call_span,
                            "`Net.http_post` requires capability `Net`",
                        );
                        self.checked.needs_tls = true;
                        if self.expect_arg_count("Net.http_post", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &t0,
                                &Type::Str,
                                args[0].span,
                                "`Net.http_post` expects URL `Str`",
                            );
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(
                                &t1,
                                &Type::Str,
                                args[1].span,
                                "`Net.http_post` expects body `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::Str), Box::new(Type::Str)))
                    }
                    "tcp_connect" => {
                        self.require_capability(
                            "Net",
                            call_span,
                            "`Net.tcp_connect` requires capability `Net`",
                        );
                        if self.expect_arg_count("Net.tcp_connect", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &t0,
                                &Type::Str,
                                args[0].span,
                                "`Net.tcp_connect` expects host `Str`",
                            );
                            self.check_http_port_arg(&args[1], "Net.tcp_connect");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::TcpConn), Box::new(Type::Str)))
                    }
                    "tcp_listen" => {
                        self.require_capability(
                            "Net",
                            call_span,
                            "`Net.tcp_listen` requires capability `Net`",
                        );
                        if self.expect_arg_count("Net.tcp_listen", 1, args.len(), call_span) {
                            self.check_http_port_arg(&args[0], "Net.tcp_listen");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(
                            Box::new(Type::TcpListener),
                            Box::new(Type::Str),
                        ))
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Net` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Http" => {
                self.record_node_type(ns_span, &Type::Unit);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Http.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "ok" => {
                        if self.expect_arg_count("Http.ok", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                "`Http.ok` expects body `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Struct("HttpRes".into()))
                    }
                    "json" => {
                        if self.expect_arg_count("Http.json", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                "`Http.json` expects body `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Struct("HttpRes".into()))
                    }
                    "status" => {
                        if self.expect_arg_count("Http.status", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Int));
                            self.expect_type(
                                &t0,
                                &Type::Int,
                                args[0].span,
                                "`Http.status` code must be `Int`",
                            );
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(
                                &t1,
                                &Type::Str,
                                args[1].span,
                                "`Http.status` body must be `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Struct("HttpRes".into()))
                    }
                    "serve" => {
                        self.require_capability(
                            "Net",
                            call_span,
                            "`Http.serve` requires capability `Net`",
                        );
                        if self.expect_arg_count("Http.serve", 2, args.len(), call_span) {
                            self.check_http_port_arg(&args[0], "Http.serve");
                            let handler_expected = Type::Fn {
                                params: vec![Type::Struct("HttpReq".into())],
                                ret: Box::new(Type::Struct("HttpRes".into())),
                            };
                            let h_ty = self.check_expr(&args[1], Some(&handler_expected));
                            self.expect_type(
                                &h_ty,
                                &handler_expected,
                                args[1].span,
                                "`Http.serve` handler must have type `fn(HttpReq) -> HttpRes`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::Unit), Box::new(Type::Str)))
                    }
                    "serve_n" => {
                        self.require_capability(
                            "Net",
                            call_span,
                            "`Http.serve_n` requires capability `Net`",
                        );
                        if self.expect_arg_count("Http.serve_n", 3, args.len(), call_span) {
                            self.check_http_port_arg(&args[0], "Http.serve_n");
                            let n_ty = self.check_expr(&args[1], Some(&Type::Int));
                            self.expect_type(
                                &n_ty,
                                &Type::Int,
                                args[1].span,
                                "`Http.serve_n` max_reqs must be `Int`",
                            );
                            let handler_expected = Type::Fn {
                                params: vec![Type::Struct("HttpReq".into())],
                                ret: Box::new(Type::Struct("HttpRes".into())),
                            };
                            let h_ty = self.check_expr(&args[2], Some(&handler_expected));
                            self.expect_type(
                                &h_ty,
                                &handler_expected,
                                args[2].span,
                                "`Http.serve_n` handler must have type `fn(HttpReq) -> HttpRes`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::Unit), Box::new(Type::Str)))
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Http` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Db" => {
                self.record_node_type(ns_span, &Type::Unit);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Db.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "open" => {
                        self.require_capability(
                            "Db",
                            call_span,
                            "`Db.open` requires capability `Db`",
                        );
                        self.checked.needs_sqlite = true;
                        if self.expect_arg_count("Db.open", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                "`Db.open` expects path `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::DbConn), Box::new(Type::Str)))
                    }
                    "memory" => {
                        self.require_capability(
                            "Db",
                            call_span,
                            "`Db.memory` requires capability `Db`",
                        );
                        self.checked.needs_sqlite = true;
                        if !self.expect_arg_count("Db.memory", 0, args.len(), call_span) {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::DbConn), Box::new(Type::Str)))
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Db` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Regex" => {
                self.record_node_type(ns_span, &Type::Unit);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Regex.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "is_match" => {
                        self.check_expected_args(
                            "Regex.is_match",
                            &[("pattern", Type::Str), ("text", Type::Str)],
                            args,
                            call_span,
                        );
                        Some(Type::Result(Box::new(Type::Bool), Box::new(Type::Str)))
                    }
                    "find" => {
                        self.check_expected_args(
                            "Regex.find",
                            &[("pattern", Type::Str), ("text", Type::Str)],
                            args,
                            call_span,
                        );
                        Some(Type::Result(
                            Box::new(Type::Option(Box::new(Type::Str))),
                            Box::new(Type::Str),
                        ))
                    }
                    "find_all" => {
                        self.check_expected_args(
                            "Regex.find_all",
                            &[("pattern", Type::Str), ("text", Type::Str)],
                            args,
                            call_span,
                        );
                        Some(Type::Result(
                            Box::new(Type::List(Box::new(Type::Str))),
                            Box::new(Type::Str),
                        ))
                    }
                    "replace" => {
                        self.check_expected_args(
                            "Regex.replace",
                            &[
                                ("pattern", Type::Str),
                                ("text", Type::Str),
                                ("replacement", Type::Str),
                            ],
                            args,
                            call_span,
                        );
                        Some(Type::Result(Box::new(Type::Str), Box::new(Type::Str)))
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Regex` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Csv" => {
                self.record_node_type(ns_span, &Type::Unit);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Csv.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "parse" => {
                        self.check_expected_args("Csv.parse", &[("raw", Type::Str)], args, call_span);
                        Some(Type::List(Box::new(Type::List(Box::new(Type::Str)))))
                    }
                    "encode" => {
                        self.check_expected_args(
                            "Csv.encode",
                            &[("rows", Type::List(Box::new(Type::List(Box::new(Type::Str)))))],
                            args,
                            call_span,
                        );
                        Some(Type::Str)
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Csv` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Zlib" => {
                self.record_node_type(ns_span, &Type::Unit);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Zlib.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "compress" => {
                        self.checked.needs_zlib = true;
                        self.check_expected_args(
                            "Zlib.compress",
                            &[("data", Type::Str)],
                            args,
                            call_span,
                        );
                        Some(Type::Result(
                            Box::new(Type::List(Box::new(Type::Byte))),
                            Box::new(Type::Str),
                        ))
                    }
                    "decompress" => {
                        self.checked.needs_zlib = true;
                        self.check_expected_args(
                            "Zlib.decompress",
                            &[("data", Type::List(Box::new(Type::Byte)))],
                            args,
                            call_span,
                        );
                        Some(Type::Result(Box::new(Type::Str), Box::new(Type::Str)))
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Zlib` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Process" => {
                self.record_node_type(ns_span, &Type::Unit);
                if !type_args.is_empty() {
                    self.expect_type_arity(
                        &format!("Process.{}", method),
                        0,
                        type_args.len(),
                        call_span,
                    );
                }
                if method == "run" {
                    self.require_capability(
                        "Process",
                        call_span,
                        "`Process.run` requires capability `Process`",
                    );
                    self.check_expected_args(
                        "Process.run",
                        &[
                            ("command", Type::Str),
                            ("args", Type::List(Box::new(Type::Str))),
                        ],
                        args,
                        call_span,
                    );
                    Some(Type::Result(
                        Box::new(Type::Struct("ProcessOut".into())),
                        Box::new(Type::Str),
                    ))
                } else {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`Process` has no method `{}`", method),
                    ));
                    Some(Type::Unknown)
                }
            }

            "Json" => {
                self.record_node_type(ns_span, &Type::Unit);
                match method {
                    "encode" => {
                        if !type_args.is_empty() {
                            self.expect_type_arity("Json.encode", 0, type_args.len(), call_span);
                        }
                        if self.expect_arg_count("Json.encode", 1, args.len(), call_span) {
                            let val_ty = self.check_expr(&args[0], None);
                            if val_ty != Type::Unknown {
                                let mut visited = HashSet::new();
                                if !self.is_valid_json_type(&val_ty, &mut visited) {
                                    self.diags.push(Diagnostic::error(
                                        "E0204",
                                        "invalid-json-type",
                                        args[0].span,
                                        format!(
                                            "`Json.encode` requires a concrete JSON-serializable type, found `{}`",
                                            val_ty.display_name()
                                        ),
                                    ));
                                } else {
                                    self.checked.json_types.insert(val_ty);
                                }
                            }
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Str)
                    }
                    "decode" => {
                        let target_ty = if self.expect_type_arity(
                            "Json.decode",
                            1,
                            type_args.len(),
                            call_span,
                        ) {
                            let t = self.resolve_type_expr(&type_args[0]);
                            self.flush_bound_checks();
                            if t != Type::Unknown {
                                let mut visited = HashSet::new();
                                if !self.is_valid_json_type(&t, &mut visited) {
                                    self.diags.push(Diagnostic::error(
                                        "E0204",
                                        "invalid-json-type",
                                        type_args[0].span(),
                                        format!(
                                            "`Json.decode` requires a concrete JSON-deserializable type, found `{}`",
                                            t.display_name()
                                        ),
                                    ));
                                } else {
                                    self.checked.json_types.insert(t.clone());
                                }
                            }
                            self.record_generic_call(call_span, vec![t.clone()]);
                            t
                        } else {
                            Type::Unknown
                        };

                        if self.expect_arg_count("Json.decode", 1, args.len(), call_span) {
                            let raw_ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &raw_ty,
                                &Type::Str,
                                args[0].span,
                                "`Json.decode` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(target_ty), Box::new(Type::Str)))
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Json` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "List" => {
                self.record_node_type(ns_span, &Type::Unit);
                match method {
                    "new" => {
                        if !self.expect_arg_count("List.new", 0, args.len(), call_span) {
                            self.check_args_fallback(args);
                        }
                        let elem_ty = if !type_args.is_empty() {
                            if self.expect_type_arity("List.new", 1, type_args.len(), call_span) {
                                let t = self.resolve_type_expr(&type_args[0]);
                                self.flush_bound_checks();
                                self.record_generic_call(call_span, vec![t.clone()]);
                                t
                            } else {
                                Type::Unknown
                            }
                        } else if let Some(Type::List(t)) = expected {
                            self.record_generic_call(call_span, vec![t.as_ref().clone()]);
                            t.as_ref().clone()
                        } else {
                            self.diags.push(
                                Diagnostic::error(
                                    "E0204",
                                    "cannot-infer-type",
                                    call_span,
                                    "cannot infer type argument for `List.new()`",
                                )
                                .with_hint(
                                    "specify `List.new[T]()` or annotate `let xs: List[T] = List.new()`",
                                ),
                            );
                            Type::Unknown
                        };
                        Some(Type::List(Box::new(elem_ty)))
                    }
                    "filled" => {
                        let explicit_t = if !type_args.is_empty() {
                            if self.expect_type_arity("List.filled", 1, type_args.len(), call_span) {
                                let t = self.resolve_type_expr(&type_args[0]);
                                self.flush_bound_checks();
                                Some(t)
                            } else {
                                Some(Type::Unknown)
                            }
                        } else if let Some(Type::List(t)) = expected {
                            Some(t.as_ref().clone())
                        } else {
                            None
                        };
                        let elem_ty = if self.expect_arg_count("List.filled", 2, args.len(), call_span) {
                            let len_ty = self.check_expr(&args[0], Some(&Type::Int));
                            self.expect_type(
                                &len_ty,
                                &Type::Int,
                                args[0].span,
                                "`List.filled` length must be `Int`",
                            );
                            let val_ty = self.check_expr(&args[1], explicit_t.as_ref());
                            if let Some(ref et) = explicit_t {
                                self.expect_type(
                                    &val_ty,
                                    et,
                                    args[1].span,
                                    "`List.filled` element type mismatch",
                                );
                                et.clone()
                            } else {
                                val_ty
                            }
                        } else {
                            self.check_args_fallback(args);
                            explicit_t.unwrap_or(Type::Unknown)
                        };
                        self.record_generic_call(call_span, vec![elem_ty.clone()]);
                        Some(Type::List(Box::new(elem_ty)))
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`List` has no static method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    }
                }
            }

            "Map" => {
                self.record_node_type(ns_span, &Type::Unit);
                if method == "new" {
                    if !self.expect_arg_count("Map.new", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    let (k_ty, v_ty) = if !type_args.is_empty() {
                        if self.expect_type_arity("Map.new", 2, type_args.len(), call_span) {
                            let k = self.resolve_type_expr(&type_args[0]);
                            let v = self.resolve_type_expr(&type_args[1]);
                            self.flush_bound_checks();
                            self.record_generic_call(call_span, vec![k.clone(), v.clone()]);
                            (k, v)
                        } else {
                            (Type::Unknown, Type::Unknown)
                        }
                    } else if let Some(Type::Map(k, v)) = expected {
                        self.record_generic_call(
                            call_span,
                            vec![k.as_ref().clone(), v.as_ref().clone()],
                        );
                        (k.as_ref().clone(), v.as_ref().clone())
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                "E0204",
                                "cannot-infer-type",
                                call_span,
                                "cannot infer type arguments for `Map.new()`",
                            )
                            .with_hint(
                                "specify `Map.new[K, V]()` or annotate `let m: Map[K, V] = Map.new()`",
                            ),
                        );
                        (Type::Unknown, Type::Unknown)
                    };
                    Some(Type::Map(Box::new(k_ty), Box::new(v_ty)))
                } else {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`Map` has no static method `{}`", method),
                    ));
                    Some(Type::Unknown)
                }
            }

            "Set" => {
                self.record_node_type(ns_span, &Type::Unit);
                if method == "new" {
                    if !self.expect_arg_count("Set.new", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    let elem_ty = if !type_args.is_empty() {
                        if self.expect_type_arity("Set.new", 1, type_args.len(), call_span) {
                            let t = self.resolve_type_expr(&type_args[0]);
                            self.flush_bound_checks();
                            self.record_generic_call(call_span, vec![t.clone()]);
                            t
                        } else {
                            Type::Unknown
                        }
                    } else if let Some(Type::Set(t)) = expected {
                        self.record_generic_call(call_span, vec![t.as_ref().clone()]);
                        t.as_ref().clone()
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                "E0204",
                                "cannot-infer-type",
                                call_span,
                                "cannot infer type argument for `Set.new()`",
                            )
                            .with_hint(
                                "specify `Set.new[T]()` or annotate `let s: Set[T] = Set.new()`",
                            ),
                        );
                        Type::Unknown
                    };
                    Some(Type::Set(Box::new(elem_ty)))
                } else {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`Set` has no static method `{}`", method),
                    ));
                    Some(Type::Unknown)
                }
            }

            "Rand" => {
                self.record_node_type(ns_span, &Type::Unit);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Rand.{}", method), 0, type_args.len(), call_span);
                }
                if method == "int" {
                    self.require_capability(
                        "Rand",
                        call_span,
                        "`Rand.int` requires capability `Rand`",
                    );
                    if self.expect_arg_count("Rand.int", 2, args.len(), call_span) {
                        let t0 = self.check_expr(&args[0], Some(&Type::Int));
                        self.expect_type(
                            &t0,
                            &Type::Int,
                            args[0].span,
                            "`Rand.int` min must be `Int`",
                        );
                        let t1 = self.check_expr(&args[1], Some(&Type::Int));
                        self.expect_type(
                            &t1,
                            &Type::Int,
                            args[1].span,
                            "`Rand.int` max must be `Int`",
                        );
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
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Int.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "to_str" => {
                        if self.expect_arg_count("Int.to_str", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Int));
                            self.expect_type(
                                &ty,
                                &Type::Int,
                                args[0].span,
                                "`Int.to_str` expects `Int`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Str)
                    }
                    "abs" => {
                        if self.expect_arg_count("Int.abs", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Int));
                            self.expect_type(
                                &ty,
                                &Type::Int,
                                args[0].span,
                                "`Int.abs` expects `Int`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Int)
                    }
                    "div" => {
                        if self.expect_arg_count("Int.div", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Int));
                            self.expect_type(
                                &t0,
                                &Type::Int,
                                args[0].span,
                                "`Int.div` dividend must be `Int`",
                            );
                            let t1 = self.check_expr(&args[1], Some(&Type::Int));
                            self.expect_type(
                                &t1,
                                &Type::Int,
                                args[1].span,
                                "`Int.div` divisor must be `Int`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Option(Box::new(Type::Int)))
                    }
                    "parse" => {
                        if self.expect_arg_count("Int.parse", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                "`Int.parse` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::Int), Box::new(Type::Str)))
                    }
                    _ => self.try_check_impl_associated_call(
                        ns,
                        method,
                        type_args,
                        args,
                        call_span,
                        expected,
                        in_error_handler,
                    ),
                }
            }

            "Int32" => {
                self.record_node_type(ns_span, &Type::Int32);
                if !type_args.is_empty() {
                    self.expect_type_arity(
                        &format!("Int32.{}", method),
                        0,
                        type_args.len(),
                        call_span,
                    );
                }
                match method {
                    "from_int" => {
                        if self.expect_arg_count("Int32.from_int", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Int));
                            self.expect_type(
                                &ty,
                                &Type::Int,
                                args[0].span,
                                "`Int32.from_int` expects `Int`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Int32)
                    }
                    "to_int" => {
                        if self.expect_arg_count("Int32.to_int", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Int32));
                            self.expect_type(
                                &ty,
                                &Type::Int32,
                                args[0].span,
                                "`Int32.to_int` expects `Int32`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Int)
                    }
                    "to_str" => {
                        if self.expect_arg_count("Int32.to_str", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Int32));
                            self.expect_type(
                                &ty,
                                &Type::Int32,
                                args[0].span,
                                "`Int32.to_str` expects `Int32`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Str)
                    }
                    "parse" => {
                        if self.expect_arg_count("Int32.parse", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                "`Int32.parse` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::Int32), Box::new(Type::Str)))
                    }
                    _ => self
                        .try_check_impl_associated_call(
                            ns,
                            method,
                            type_args,
                            args,
                            call_span,
                            expected,
                            in_error_handler,
                        )
                        .or_else(|| {
                            self.check_args_fallback(args);
                            self.diags.push(Diagnostic::error(
                                "E0102",
                                "unknown-method",
                                call_span,
                                format!("`Int32` has no method `{}`", method),
                            ));
                            Some(Type::Unknown)
                        }),
                }
            }

            "Byte" => {
                self.record_node_type(ns_span, &Type::Byte);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Byte.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "from_int" => {
                        if self.expect_arg_count("Byte.from_int", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Int));
                            self.expect_type(
                                &ty,
                                &Type::Int,
                                args[0].span,
                                "`Byte.from_int` expects `Int`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Byte)
                    }
                    "to_int" => {
                        if self.expect_arg_count("Byte.to_int", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Byte));
                            self.expect_type(
                                &ty,
                                &Type::Byte,
                                args[0].span,
                                "`Byte.to_int` expects `Byte`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Int)
                    }
                    "to_str" => {
                        if self.expect_arg_count("Byte.to_str", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Byte));
                            self.expect_type(
                                &ty,
                                &Type::Byte,
                                args[0].span,
                                "`Byte.to_str` expects `Byte`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Str)
                    }
                    _ => self
                        .try_check_impl_associated_call(
                            ns,
                            method,
                            type_args,
                            args,
                            call_span,
                            expected,
                            in_error_handler,
                        )
                        .or_else(|| {
                            self.check_args_fallback(args);
                            self.diags.push(Diagnostic::error(
                                "E0102",
                                "unknown-method",
                                call_span,
                                format!("`Byte` has no method `{}`", method),
                            ));
                            Some(Type::Unknown)
                        }),
                }
            }

            "Float" => {
                self.record_node_type(ns_span, &Type::Float);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Float.{}", method), 0, type_args.len(), call_span);
                }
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
                    "parse" => {
                        if self.expect_arg_count("Float.parse", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                "`Float.parse` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Result(Box::new(Type::Float), Box::new(Type::Str)))
                    }
                    "sqrt" | "abs" | "floor" | "ceil" | "round" | "exp" | "log" | "sin" | "cos"
                    | "tan" => {
                        if self.expect_arg_count(&format!("Float.{}", method), 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Float));
                            self.expect_type(
                                &ty,
                                &Type::Float,
                                args[0].span,
                                &format!("`Float.{}` expects `Float`", method),
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Float)
                    }
                    "pow" | "min" | "max" => {
                        if self.expect_arg_count(&format!("Float.{}", method), 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Float));
                            self.expect_type(
                                &t0,
                                &Type::Float,
                                args[0].span,
                                &format!("`Float.{}` expects `Float`", method),
                            );
                            let t1 = self.check_expr(&args[1], Some(&Type::Float));
                            self.expect_type(
                                &t1,
                                &Type::Float,
                                args[1].span,
                                &format!("`Float.{}` expects `Float`", method),
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Float)
                    }
                    "is_nan" | "is_inf" => {
                        if self.expect_arg_count(&format!("Float.{}", method), 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Float));
                            self.expect_type(
                                &ty,
                                &Type::Float,
                                args[0].span,
                                &format!("`Float.{}` expects `Float`", method),
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Bool)
                    }
                    _ => self
                        .try_check_impl_associated_call(
                            ns,
                            method,
                            type_args,
                            args,
                            call_span,
                            expected,
                            in_error_handler,
                        )
                        .or_else(|| {
                            self.check_args_fallback(args);
                            self.diags.push(Diagnostic::error(
                                "E0102",
                                "unknown-method",
                                call_span,
                                format!("`Float` has no method `{}`", method),
                            ));
                            Some(Type::Unknown)
                        }),
                }
            }

            "Bool" => {
                self.record_node_type(ns_span, &Type::Bool);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Bool.{}", method), 0, type_args.len(), call_span);
                }
                if method == "to_str" {
                    if self.expect_arg_count("Bool.to_str", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Bool));
                        self.expect_type(
                            &ty,
                            &Type::Bool,
                            args[0].span,
                            "`Bool.to_str` expects `Bool`",
                        );
                    } else {
                        self.check_args_fallback(args);
                    }
                    Some(Type::Str)
                } else {
                    self.try_check_impl_associated_call(
                        ns,
                        method,
                        type_args,
                        args,
                        call_span,
                        expected,
                        in_error_handler,
                    )
                    .or_else(|| {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Bool` has no method `{}`", method),
                        ));
                        Some(Type::Unknown)
                    })
                }
            }

            "Str" => {
                self.record_node_type(ns_span, &Type::Str);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Str.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "len" => {
                        if self.expect_arg_count("Str.len", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                "`Str.len` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Int)
                    }
                    "contains" => {
                        if self.expect_arg_count("Str.contains", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &t0,
                                &Type::Str,
                                args[0].span,
                                "`Str.contains` expects `Str`",
                            );
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(
                                &t1,
                                &Type::Str,
                                args[1].span,
                                "`Str.contains` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Bool)
                    }
                    "trim" => {
                        if self.expect_arg_count("Str.trim", 1, args.len(), call_span) {
                            let ty = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &ty,
                                &Type::Str,
                                args[0].span,
                                "`Str.trim` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Str)
                    }
                    "concat" => {
                        if self.expect_arg_count("Str.concat", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &t0,
                                &Type::Str,
                                args[0].span,
                                "`Str.concat` expects `Str`",
                            );
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(
                                &t1,
                                &Type::Str,
                                args[1].span,
                                "`Str.concat` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Str)
                    }
                    "lines" => {
                        if self.expect_arg_count("Str.lines", 1, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &t0,
                                &Type::Str,
                                args[0].span,
                                "`Str.lines` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::List(Box::new(Type::Str)))
                    }
                    "split" => {
                        if self.expect_arg_count("Str.split", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &t0,
                                &Type::Str,
                                args[0].span,
                                "`Str.split` expects `Str`",
                            );
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(
                                &t1,
                                &Type::Str,
                                args[1].span,
                                "`Str.split` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::List(Box::new(Type::Str)))
                    }
                    "starts_with" => {
                        if self.expect_arg_count("Str.starts_with", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &t0,
                                &Type::Str,
                                args[0].span,
                                "`Str.starts_with` expects `Str`",
                            );
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(
                                &t1,
                                &Type::Str,
                                args[1].span,
                                "`Str.starts_with` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Bool)
                    }
                    "replace" => {
                        if self.expect_arg_count("Str.replace", 3, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &t0,
                                &Type::Str,
                                args[0].span,
                                "`Str.replace` expects `Str`",
                            );
                            let t1 = self.check_expr(&args[1], Some(&Type::Str));
                            self.expect_type(
                                &t1,
                                &Type::Str,
                                args[1].span,
                                "`Str.replace` expects `Str`",
                            );
                            let t2 = self.check_expr(&args[2], Some(&Type::Str));
                            self.expect_type(
                                &t2,
                                &Type::Str,
                                args[2].span,
                                "`Str.replace` expects `Str`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Some(Type::Str)
                    }
                    "from_byte" => {
                        self.check_expected_args(
                            "Str.from_byte",
                            &[("byte", Type::Byte)],
                            args,
                            call_span,
                        );
                        Some(Type::Str)
                    }
                    "char_at" => {
                        self.check_expected_args(
                            "Str.char_at",
                            &[("string", Type::Str), ("index", Type::Int)],
                            args,
                            call_span,
                        );
                        Some(Type::Option(Box::new(Type::Str)))
                    }
                    "chars" => {
                        self.check_expected_args("Str.chars", &[("string", Type::Str)], args, call_span);
                        Some(Type::List(Box::new(Type::Str)))
                    }
                    "bytes" => {
                        self.check_expected_args("Str.bytes", &[("string", Type::Str)], args, call_span);
                        Some(Type::List(Box::new(Type::Byte)))
                    }
                    "slice" => {
                        self.check_expected_args(
                            "Str.slice",
                            &[
                                ("string", Type::Str),
                                ("start", Type::Int),
                                ("end", Type::Int),
                            ],
                            args,
                            call_span,
                        );
                        Some(Type::Str)
                    }
                    "to_lower" | "to_upper" => {
                        self.check_expected_args(
                            &format!("Str.{}", method),
                            &[("string", Type::Str)],
                            args,
                            call_span,
                        );
                        Some(Type::Str)
                    }
                    "ends_with" => {
                        self.check_expected_args(
                            "Str.ends_with",
                            &[("string", Type::Str), ("suffix", Type::Str)],
                            args,
                            call_span,
                        );
                        Some(Type::Bool)
                    }
                    "index_of" => {
                        self.check_expected_args(
                            "Str.index_of",
                            &[("string", Type::Str), ("substring", Type::Str)],
                            args,
                            call_span,
                        );
                        Some(Type::Option(Box::new(Type::Int)))
                    }
                    _ => self
                        .try_check_impl_associated_call(
                            ns,
                            method,
                            type_args,
                            args,
                            call_span,
                            expected,
                            in_error_handler,
                        )
                        .or_else(|| {
                            self.check_args_fallback(args);
                            self.diags.push(Diagnostic::error(
                                "E0102",
                                "unknown-method",
                                call_span,
                                format!("`Str` has no method `{}`", method),
                            ));
                            Some(Type::Unknown)
                        }),
                }
            }

            "Option" => {
                self.record_node_type(ns_span, &Type::Unit);
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Option.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "Some" => {
                        let inner_exp = match expected {
                            Some(Type::Option(inner)) => Some(inner.as_ref()),
                            _ => None,
                        };
                        if self.expect_arg_count("Option.Some", 1, args.len(), call_span) {
                            let t = self.check_expr(&args[0], inner_exp);
                            if let Some(exp) = inner_exp {
                                self.expect_type(
                                    &t,
                                    exp,
                                    args[0].span,
                                    "`Option.Some` payload mismatch",
                                );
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
                        if self.expect_arg_count(
                            &format!("Option.{}", method),
                            1,
                            args.len(),
                            call_span,
                        ) {
                            let ty = self.check_expr(&args[0], None);
                            if !matches!(ty, Type::Option(_) | Type::Unknown) {
                                self.diags.push(Diagnostic::error(
                                    "E0204",
                                    "type-mismatch",
                                    args[0].span,
                                    format!(
                                        "`Option.{}` expects `Option[T]`, found `{}`",
                                        method,
                                        ty.display_name()
                                    ),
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
                                        format!(
                                            "`Option.unwrap_or` expects `Option[T]`, found `{}`",
                                            other.display_name()
                                        ),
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
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Result.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "Ok" => Some(self.check_result_ctor(
                        "Result.Ok",
                        true,
                        args,
                        call_span,
                        expected,
                    )),
                    "Err" => Some(self.check_result_ctor(
                        "Result.Err",
                        false,
                        args,
                        call_span,
                        expected,
                    )),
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

            _ if self.active_type_params.contains_key(ns) => {
                let bound = self.active_type_params.get(ns).cloned().flatten();
                self.record_node_type(ns_span, &Type::TypeParam(ns.to_string()));
                if let Some(trait_name) = bound {
                    if let Some(tinfo) = self.checked.traits.get(&trait_name).cloned() {
                        if let Some(sig) = tinfo.methods.iter().find(|m| m.name == method) {
                            if sig.self_mode.is_some() {
                                self.check_args_fallback(args);
                                self.diags.push(Diagnostic::error(
                                    "E0204",
                                    "method-requires-receiver",
                                    call_span,
                                    format!(
                                        "`{}.{}` takes `self` and must be called on a value",
                                        ns, method
                                    ),
                                ));
                                return Some(Type::Unknown);
                            }
                            let mut subst = HashMap::new();
                            subst.insert("Self".into(), Type::TypeParam(ns.to_string()));
                            let ret = self.check_sig_call(
                                sig,
                                &[],
                                &subst,
                                type_args,
                                args,
                                call_span,
                                expected,
                                in_error_handler,
                            );
                            self.record_method_target(call_span, ns, method);
                            return Some(ret);
                        }
                    }
                }
                self.check_args_fallback(args);
                self.diags.push(Diagnostic::error(
                    "E0102",
                    "unknown-method",
                    call_span,
                    format!("type parameter `{}` has no associated function `{}`", ns, method),
                ));
                Some(Type::Unknown)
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
                    if !type_args.is_empty() {
                        self.expect_type_arity(&format!("{}.parse", ns), 0, type_args.len(), call_span);
                    }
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
                } else if let Some(ret) = self.try_check_impl_associated_call(
                    ns,
                    method,
                    type_args,
                    args,
                    call_span,
                    expected,
                    in_error_handler,
                ) {
                    Some(ret)
                } else {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!(
                            "type `{}` has no method `{}` (did you mean `.parse(...)`?)",
                            ns, method
                        ),
                    ));
                    Some(Type::Unknown)
                }
            }

            _ if self.checked.structs.contains_key(ns) => {
                self.record_node_type(ns_span, &Type::Unit);
                if let Some(ret) = self.try_check_impl_associated_call(
                    ns,
                    method,
                    type_args,
                    args,
                    call_span,
                    expected,
                    in_error_handler,
                ) {
                    Some(ret)
                } else {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("struct `{}` has no associated function `{}`", ns, method),
                    ));
                    Some(Type::Unknown)
                }
            }

            _ if self.checked.enums.contains_key(ns) => {
                let info = self.checked.enums.get(ns).unwrap().clone();
                if info.variants.iter().any(|v| v.name == method) {
                    Some(self.check_enum_variant_call(
                        &info, ns, ns_span, method, type_args, args, call_span, expected,
                    ))
                } else if let Some(ret) = self.try_check_impl_associated_call(
                    ns,
                    method,
                    type_args,
                    args,
                    call_span,
                    expected,
                    in_error_handler,
                ) {
                    self.record_node_type(ns_span, &Type::Unit);
                    Some(ret)
                } else {
                    self.record_node_type(ns_span, &Type::Enum(ns.to_string()));
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-variant",
                        call_span,
                        format!("`{}` has no variant or method `{}`", ns, method),
                    ));
                    Some(Type::Unknown)
                }
            }

            _ if self.checked.errors.contains_key(ns) => {
                let info = self.checked.errors.get(ns).unwrap().clone();
                if info.variants.iter().any(|v| v.name == method) {
                    let ty = Type::Error(ns.to_string());
                    self.record_node_type(ns_span, &ty);
                    if !type_args.is_empty() {
                        self.expect_type_arity(
                            &format!("{}.{}", ns, method),
                            0,
                            type_args.len(),
                            call_span,
                        );
                    }
                    Some(self.check_variant_call(&info, ns, method, args, call_span, ty))
                } else if let Some(ret) = self.try_check_impl_associated_call(
                    ns,
                    method,
                    type_args,
                    args,
                    call_span,
                    expected,
                    in_error_handler,
                ) {
                    self.record_node_type(ns_span, &Type::Unit);
                    Some(ret)
                } else {
                    let ty = Type::Error(ns.to_string());
                    self.record_node_type(ns_span, &ty);
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-variant",
                        call_span,
                        format!("`{}` has no variant `{}`", ns, method),
                    ));
                    Some(Type::Unknown)
                }
            }

            _ => None,
        }
    }

    fn check_http_port_arg(&mut self, arg: &Expr, fn_name: &str) {
        let port_ty = self.check_expr(arg, Some(&Type::Int));
        if port_ty != Type::Unknown && self.checked.resolve_base_type(&port_ty) != Type::Int {
            self.diags.push(Diagnostic::error(
                "E0204",
                "type-mismatch",
                arg.span,
                format!(
                    "`{}` port must be `Int` or a `distinct Int` type (e.g. `Port`), found `{}`",
                    fn_name,
                    port_ty.display_name()
                ),
            ));
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn try_check_impl_associated_call(
        &mut self,
        type_name: &str,
        method: &str,
        type_args: &[TypeExpr],
        args: &[Expr],
        call_span: Span,
        expected: Option<&Type>,
        in_error_handler: bool,
    ) -> Option<Type> {
        let key = (type_name.to_string(), method.to_string());
        let sig = self.checked.methods.get(&key)?.clone();
        if sig.self_mode.is_some() {
            self.check_args_fallback(args);
            self.diags.push(Diagnostic::error(
                "E0204",
                "method-requires-receiver",
                call_span,
                format!(
                    "`{}.{}` takes `self` and must be called on a value",
                    type_name, method
                ),
            ));
            return Some(Type::Unknown);
        }
        let impl_tps = self
            .method_impl_info
            .get(&key)
            .map(|(tps, _)| tps.clone())
            .unwrap_or_default();
        let ret = self.check_sig_call(
            &sig,
            &impl_tps,
            &HashMap::new(),
            type_args,
            args,
            call_span,
            expected,
            in_error_handler,
        );
        self.record_method_target(call_span, type_name, method);
        Some(ret)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_enum_variant_call(
        &mut self,
        info: &EnumInfo,
        ns: &str,
        ns_span: Span,
        method: &str,
        type_args: &[TypeExpr],
        args: &[Expr],
        call_span: Span,
        expected: Option<&Type>,
    ) -> Type {
        if info.type_params.is_empty() {
            let ty = Type::Enum(ns.to_string());
            self.record_node_type(ns_span, &ty);
            if !type_args.is_empty() {
                self.expect_type_arity(&format!("{}.{}", ns, method), 0, type_args.len(), call_span);
            }
            return self.check_variant_call(info, ns, method, args, call_span, ty);
        }

        let Some(v) = info.variants.iter().find(|v| v.name == method) else {
            self.record_node_type(ns_span, &Type::Unknown);
            self.check_args_fallback(args);
            return Type::Unknown;
        };

        let synthetic_sig = FnSig {
            name: format!("{}.{}", ns, method),
            type_params: info.type_params.clone(),
            self_mode: None,
            params: v.fields.clone(),
            ret: Type::GenericEnum(
                ns.to_string(),
                info.type_params
                    .iter()
                    .map(|(n, _)| Type::TypeParam(n.clone()))
                    .collect(),
            ),
            err: None,
            uses: BTreeSet::new(),
        };
        let ret_ty = self.check_sig_call(
            &synthetic_sig,
            &[],
            &HashMap::new(),
            type_args,
            args,
            call_span,
            expected,
            false,
        );
        self.record_node_type(ns_span, &ret_ty);
        ret_ty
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

    #[allow(clippy::too_many_arguments)]
    fn check_method_call(
        &mut self,
        base: &Expr,
        base_ty: &Type,
        method: &str,
        type_args: &[TypeExpr],
        args: &[Expr],
        call_span: Span,
        expected: Option<&Type>,
        in_error_handler: bool,
    ) -> Type {
        // User-defined TypeParam with trait bound
        if let Type::TypeParam(tp_name) = base_ty {
            let bound = self
                .active_type_params
                .get(tp_name)
                .cloned()
                .flatten();
            if let Some(trait_name) = bound {
                if let Some(trait_info) = self.checked.traits.get(&trait_name).cloned() {
                    if let Some(sig) = trait_info.methods.iter().find(|m| m.name == method) {
                        match sig.self_mode {
                            None => {
                                self.check_args_fallback(args);
                                self.diags.push(Diagnostic::error(
                                    "E0204",
                                    "associated-fn-not-method",
                                    call_span,
                                    format!(
                                        "`{}.{}` is an associated function, not an instance method",
                                        trait_name, method
                                    ),
                                ));
                                return Type::Unknown;
                            }
                            Some(SelfMode::Mut) => {
                                self.verify_mutable_receiver(base, method);
                            }
                            Some(SelfMode::Borrow) => {}
                        }
                        let mut subst = HashMap::new();
                        subst.insert("Self".into(), Type::TypeParam(tp_name.clone()));
                        let ret = self.check_sig_call(
                            sig,
                            &[],
                            &subst,
                            type_args,
                            args,
                            call_span,
                            expected,
                            in_error_handler,
                        );
                        self.record_method_target(call_span, tp_name, method);
                        return ret;
                    }
                }
            }
            self.check_args_fallback(args);
            self.diags.push(Diagnostic::error(
                "E0204",
                "unknown-method",
                call_span,
                format!("type parameter `{}` has no method `{}`", tp_name, method),
            ));
            return Type::Unknown;
        }

        match base_ty {
            Type::Str => match method {
                "len" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.len", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Str.len", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Int
                }
                "contains" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.contains", 0, type_args.len(), call_span);
                    }
                    if self.expect_arg_count("Str.contains", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Str));
                        self.expect_type(&ty, &Type::Str, args[0].span, "`contains` expects `Str`");
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Bool
                }
                "trim" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.trim", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Str.trim", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                "concat" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.concat", 0, type_args.len(), call_span);
                    }
                    if self.expect_arg_count("Str.concat", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Str));
                        self.expect_type(&ty, &Type::Str, args[0].span, "`concat` expects `Str`");
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                "lines" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.lines", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Str.lines", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::List(Box::new(Type::Str))
                }
                "split" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.split", 0, type_args.len(), call_span);
                    }
                    if self.expect_arg_count("Str.split", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Str));
                        self.expect_type(&ty, &Type::Str, args[0].span, "`split` expects `Str`");
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::List(Box::new(Type::Str))
                }
                "starts_with" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.starts_with", 0, type_args.len(), call_span);
                    }
                    if self.expect_arg_count("Str.starts_with", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Str));
                        self.expect_type(
                            &ty,
                            &Type::Str,
                            args[0].span,
                            "`starts_with` expects `Str`",
                        );
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Bool
                }
                "replace" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.replace", 0, type_args.len(), call_span);
                    }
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
                "char_at" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.char_at", 0, type_args.len(), call_span);
                    }
                    self.check_expected_args("Str.char_at", &[("index", Type::Int)], args, call_span);
                    Type::Option(Box::new(Type::Str))
                }
                "chars" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.chars", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Str.chars", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::List(Box::new(Type::Str))
                }
                "bytes" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.bytes", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Str.bytes", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::List(Box::new(Type::Byte))
                }
                "slice" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.slice", 0, type_args.len(), call_span);
                    }
                    self.check_expected_args(
                        "Str.slice",
                        &[("start", Type::Int), ("end", Type::Int)],
                        args,
                        call_span,
                    );
                    Type::Str
                }
                "to_lower" | "to_upper" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity(&format!("Str.{}", method), 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count(&format!("Str.{}", method), 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                "ends_with" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.ends_with", 0, type_args.len(), call_span);
                    }
                    self.check_expected_args("Str.ends_with", &[("suffix", Type::Str)], args, call_span);
                    Type::Bool
                }
                "index_of" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Str.index_of", 0, type_args.len(), call_span);
                    }
                    self.check_expected_args("Str.index_of", &[("substring", Type::Str)], args, call_span);
                    Type::Option(Box::new(Type::Int))
                }
                _ => self
                    .try_check_user_instance_method(
                        base,
                        base_ty,
                        method,
                        type_args,
                        args,
                        call_span,
                        expected,
                        in_error_handler,
                    )
                    .unwrap_or_else(|| {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Str` has no method `{}`", method),
                        ));
                        Type::Unknown
                    }),
            },

            Type::List(inner) => match method {
                "len" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("List.len", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("List.len", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Int
                }
                "get" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("List.get", 0, type_args.len(), call_span);
                    }
                    if self.expect_arg_count("List.get", 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Int));
                        self.expect_type(
                            &ty,
                            &Type::Int,
                            args[0].span,
                            "`List.get` index must be `Int`",
                        );
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Option(inner.clone())
                }
                "push" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("List.push", 0, type_args.len(), call_span);
                    }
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
                "set" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("List.set", 0, type_args.len(), call_span);
                    }
                    self.verify_mutable_receiver(base, "set");
                    if self.expect_arg_count("List.set", 2, args.len(), call_span) {
                        let ti = self.check_expr(&args[0], Some(&Type::Int));
                        self.expect_type(
                            &ti,
                            &Type::Int,
                            args[0].span,
                            "`List.set` index must be `Int`",
                        );
                        let tv = self.check_expr(&args[1], Some(inner));
                        self.expect_type(
                            &tv,
                            inner,
                            args[1].span,
                            "`List.set` element type mismatch",
                        );
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Bool
                }
                "map" => {
                    let explicit_u = if !type_args.is_empty() {
                        if self.expect_type_arity("List.map", 1, type_args.len(), call_span) {
                            let u = self.resolve_type_expr(&type_args[0]);
                            self.flush_bound_checks();
                            Some(u)
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    let u_hint = explicit_u.or_else(|| match expected {
                        Some(Type::List(u)) => Some(u.as_ref().clone()),
                        _ => None,
                    });
                    if self.expect_arg_count("List.map", 1, args.len(), call_span) {
                        let fn_expected = Type::Fn {
                            params: vec![inner.as_ref().clone()],
                            ret: Box::new(u_hint.clone().unwrap_or(Type::Unknown)),
                        };
                        let f_ty = self.check_expr(&args[0], Some(&fn_expected));
                        match f_ty {
                            Type::Fn { params, ret } => {
                                if params.len() != 1 || !self.types_compatible(&params[0], inner) {
                                    self.expect_type(
                                        &Type::Fn {
                                            params,
                                            ret: ret.clone(),
                                        },
                                        &fn_expected,
                                        args[0].span,
                                        "`List.map` callback type mismatch",
                                    );
                                }
                                let out_elem = if let Some(ref uh) = u_hint {
                                    self.expect_type(
                                        &ret,
                                        uh,
                                        args[0].span,
                                        "`List.map` callback return type mismatch",
                                    );
                                    if *uh != Type::Unknown {
                                        uh.clone()
                                    } else {
                                        *ret
                                    }
                                } else {
                                    *ret
                                };
                                Type::List(Box::new(out_elem))
                            }
                            Type::Unknown => Type::List(Box::new(u_hint.unwrap_or(Type::Unknown))),
                            other => {
                                self.diags.push(Diagnostic::error(
                                    "E0204",
                                    "type-mismatch",
                                    args[0].span,
                                    format!(
                                        "`List.map` expects a function `fn({}) -> ...`, found `{}`",
                                        inner.display_name(),
                                        other.display_name()
                                    ),
                                ));
                                Type::List(Box::new(u_hint.unwrap_or(Type::Unknown)))
                            }
                        }
                    } else {
                        self.check_args_fallback(args);
                        Type::List(Box::new(u_hint.unwrap_or(Type::Unknown)))
                    }
                }
                "filter" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("List.filter", 0, type_args.len(), call_span);
                    }
                    if self.expect_arg_count("List.filter", 1, args.len(), call_span) {
                        let fn_expected = Type::Fn {
                            params: vec![inner.as_ref().clone()],
                            ret: Box::new(Type::Bool),
                        };
                        let f_ty = self.check_expr(&args[0], Some(&fn_expected));
                        self.expect_type(
                            &f_ty,
                            &fn_expected,
                            args[0].span,
                            "`List.filter` expects predicate `fn(T) -> Bool`",
                        );
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::List(inner.clone())
                }
                "any" | "all" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity(&format!("List.{}", method), 0, type_args.len(), call_span);
                    }
                    if self.expect_arg_count(&format!("List.{}", method), 1, args.len(), call_span) {
                        let fn_expected = Type::Fn {
                            params: vec![inner.as_ref().clone()],
                            ret: Box::new(Type::Bool),
                        };
                        let f_ty = self.check_expr(&args[0], Some(&fn_expected));
                        self.expect_type(
                            &f_ty,
                            &fn_expected,
                            args[0].span,
                            &format!("`List.{}` expects predicate `fn(T) -> Bool`", method),
                        );
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Bool
                }
                "each" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("List.each", 0, type_args.len(), call_span);
                    }
                    if self.expect_arg_count("List.each", 1, args.len(), call_span) {
                        let fn_expected = Type::Fn {
                            params: vec![inner.as_ref().clone()],
                            ret: Box::new(Type::Unit),
                        };
                        let f_ty = self.check_expr(&args[0], Some(&fn_expected));
                        self.expect_type(
                            &f_ty,
                            &fn_expected,
                            args[0].span,
                            "`List.each` expects callback `fn(T) -> Unit`",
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

            Type::DbConn => {
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("DbConn.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "exec" => {
                        self.require_capability(
                            "Db",
                            call_span,
                            "`DbConn.exec` requires capability `Db`",
                        );
                        self.checked.needs_sqlite = true;
                        let params_expected = Type::List(Box::new(Type::Str));
                        if self.expect_arg_count("DbConn.exec", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &t0,
                                &Type::Str,
                                args[0].span,
                                "`DbConn.exec` sql must be `Str`",
                            );
                            let t1 = self.check_expr(&args[1], Some(&params_expected));
                            self.expect_type(
                                &t1,
                                &params_expected,
                                args[1].span,
                                "`DbConn.exec` params must be `List[Str]`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Type::Result(Box::new(Type::Int), Box::new(Type::Str))
                    }
                    "query" => {
                        self.require_capability(
                            "Db",
                            call_span,
                            "`DbConn.query` requires capability `Db`",
                        );
                        self.checked.needs_sqlite = true;
                        let params_expected = Type::List(Box::new(Type::Str));
                        if self.expect_arg_count("DbConn.query", 2, args.len(), call_span) {
                            let t0 = self.check_expr(&args[0], Some(&Type::Str));
                            self.expect_type(
                                &t0,
                                &Type::Str,
                                args[0].span,
                                "`DbConn.query` sql must be `Str`",
                            );
                            let t1 = self.check_expr(&args[1], Some(&params_expected));
                            self.expect_type(
                                &t1,
                                &params_expected,
                                args[1].span,
                                "`DbConn.query` params must be `List[Str]`",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Type::Result(
                            Box::new(Type::List(Box::new(Type::Map(
                                Box::new(Type::Str),
                                Box::new(Type::Str),
                            )))),
                            Box::new(Type::Str),
                        )
                    }
                    "close" => {
                        self.require_capability(
                            "Db",
                            call_span,
                            "`DbConn.close` requires capability `Db`",
                        );
                        self.checked.needs_sqlite = true;
                        if !self.expect_arg_count("DbConn.close", 0, args.len(), call_span) {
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
                            format!("`DbConn` has no method `{}`", method),
                        ));
                        Type::Unknown
                    }
                }
            }

            Type::TcpListener => {
                if !type_args.is_empty() {
                    self.expect_type_arity(
                        &format!("TcpListener.{}", method),
                        0,
                        type_args.len(),
                        call_span,
                    );
                }
                match method {
                    "accept" => {
                        self.require_capability(
                            "Net",
                            call_span,
                            "`TcpListener.accept` requires capability `Net`",
                        );
                        if !self.expect_arg_count("TcpListener.accept", 0, args.len(), call_span) {
                            self.check_args_fallback(args);
                        }
                        Type::Result(Box::new(Type::TcpConn), Box::new(Type::Str))
                    }
                    "close" => {
                        self.require_capability(
                            "Net",
                            call_span,
                            "`TcpListener.close` requires capability `Net`",
                        );
                        if !self.expect_arg_count("TcpListener.close", 0, args.len(), call_span) {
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
                            format!("`TcpListener` has no method `{}`", method),
                        ));
                        Type::Unknown
                    }
                }
            }

            Type::TcpConn => {
                if !type_args.is_empty() {
                    self.expect_type_arity(
                        &format!("TcpConn.{}", method),
                        0,
                        type_args.len(),
                        call_span,
                    );
                }
                match method {
                    "write_str" => {
                        self.require_capability(
                            "Net",
                            call_span,
                            "`TcpConn.write_str` requires capability `Net`",
                        );
                        self.check_expected_args(
                            "TcpConn.write_str",
                            &[("data", Type::Str)],
                            args,
                            call_span,
                        );
                        Type::Result(Box::new(Type::Unit), Box::new(Type::Str))
                    }
                    "read_str" => {
                        self.require_capability(
                            "Net",
                            call_span,
                            "`TcpConn.read_str` requires capability `Net`",
                        );
                        self.check_expected_args(
                            "TcpConn.read_str",
                            &[("max_bytes", Type::Int)],
                            args,
                            call_span,
                        );
                        Type::Result(Box::new(Type::Str), Box::new(Type::Str))
                    }
                    "close" => {
                        self.require_capability(
                            "Net",
                            call_span,
                            "`TcpConn.close` requires capability `Net`",
                        );
                        if !self.expect_arg_count("TcpConn.close", 0, args.len(), call_span) {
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
                            format!("`TcpConn` has no method `{}`", method),
                        ));
                        Type::Unknown
                    }
                }
            }

            Type::Map(k, v) => {
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Map.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "set" => {
                        self.verify_mutable_receiver(base, "set");
                        if self.expect_arg_count("Map.set", 2, args.len(), call_span) {
                            let tk = self.check_expr(&args[0], Some(k));
                            self.expect_type(&tk, k, args[0].span, "`Map.set` key type mismatch");
                            let tv = self.check_expr(&args[1], Some(v));
                            self.expect_type(&tv, v, args[1].span, "`Map.set` value type mismatch");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Type::Unit
                    }
                    "get" => {
                        if self.expect_arg_count("Map.get", 1, args.len(), call_span) {
                            let tk = self.check_expr(&args[0], Some(k));
                            self.expect_type(&tk, k, args[0].span, "`Map.get` key type mismatch");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Type::Option(v.clone())
                    }
                    "has" => {
                        if self.expect_arg_count("Map.has", 1, args.len(), call_span) {
                            let tk = self.check_expr(&args[0], Some(k));
                            self.expect_type(&tk, k, args[0].span, "`Map.has` key type mismatch");
                        } else {
                            self.check_args_fallback(args);
                        }
                        Type::Bool
                    }
                    "remove" => {
                        self.verify_mutable_receiver(base, "remove");
                        if self.expect_arg_count("Map.remove", 1, args.len(), call_span) {
                            let tk = self.check_expr(&args[0], Some(k));
                            self.expect_type(
                                &tk,
                                k,
                                args[0].span,
                                "`Map.remove` key type mismatch",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Type::Bool
                    }
                    "len" => {
                        if !self.expect_arg_count("Map.len", 0, args.len(), call_span) {
                            self.check_args_fallback(args);
                        }
                        Type::Int
                    }
                    "keys" => {
                        if !self.expect_arg_count("Map.keys", 0, args.len(), call_span) {
                            self.check_args_fallback(args);
                        }
                        Type::List(k.clone())
                    }
                    _ => {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Map` has no method `{}`", method),
                        ));
                        Type::Unknown
                    }
                }
            }

            Type::Set(inner) => {
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Set.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "insert" => {
                        self.verify_mutable_receiver(base, "insert");
                        if self.expect_arg_count("Set.insert", 1, args.len(), call_span) {
                            let tv = self.check_expr(&args[0], Some(inner));
                            self.expect_type(
                                &tv,
                                inner,
                                args[0].span,
                                "`Set.insert` element type mismatch",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Type::Bool
                    }
                    "has" => {
                        if self.expect_arg_count("Set.has", 1, args.len(), call_span) {
                            let tv = self.check_expr(&args[0], Some(inner));
                            self.expect_type(
                                &tv,
                                inner,
                                args[0].span,
                                "`Set.has` element type mismatch",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Type::Bool
                    }
                    "remove" => {
                        self.verify_mutable_receiver(base, "remove");
                        if self.expect_arg_count("Set.remove", 1, args.len(), call_span) {
                            let tv = self.check_expr(&args[0], Some(inner));
                            self.expect_type(
                                &tv,
                                inner,
                                args[0].span,
                                "`Set.remove` element type mismatch",
                            );
                        } else {
                            self.check_args_fallback(args);
                        }
                        Type::Bool
                    }
                    "len" => {
                        if !self.expect_arg_count("Set.len", 0, args.len(), call_span) {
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
                            format!("`Set` has no method `{}`", method),
                        ));
                        Type::Unknown
                    }
                }
            }

            Type::Option(inner) => {
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Option.{}", method), 0, type_args.len(), call_span);
                }
                match method {
                    "is_some" | "is_none" => {
                        if !self.expect_arg_count(
                            &format!("Option.{}", method),
                            0,
                            args.len(),
                            call_span,
                        ) {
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
                }
            }

            Type::Task(inner) => {
                if !type_args.is_empty() {
                    self.expect_type_arity(&format!("Task.{}", method), 0, type_args.len(), call_span);
                }
                if method == "join" {
                    if !self.expect_arg_count("Task.join", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    inner.as_ref().clone()
                } else {
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0102",
                        "unknown-method",
                        call_span,
                        format!("`Task` has no method `{}`", method),
                    ));
                    Type::Unknown
                }
            }

            Type::Int => match method {
                "to_str" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Int.to_str", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Int.to_str", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                "abs" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Int.abs", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Int.abs", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Int
                }
                _ => self
                    .try_check_user_instance_method(
                        base,
                        base_ty,
                        method,
                        type_args,
                        args,
                        call_span,
                        expected,
                        in_error_handler,
                    )
                    .unwrap_or_else(|| {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Int` has no method `{}`", method),
                        ));
                        Type::Unknown
                    }),
            },

            Type::Int32 => match method {
                "to_str" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Int32.to_str", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Int32.to_str", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                "to_int" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Int32.to_int", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Int32.to_int", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Int
                }
                _ => self
                    .try_check_user_instance_method(
                        base,
                        base_ty,
                        method,
                        type_args,
                        args,
                        call_span,
                        expected,
                        in_error_handler,
                    )
                    .unwrap_or_else(|| {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Int32` has no method `{}`", method),
                        ));
                        Type::Unknown
                    }),
            },

            Type::Byte => match method {
                "to_str" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Byte.to_str", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Byte.to_str", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                "to_int" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Byte.to_int", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Byte.to_int", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Int
                }
                _ => self
                    .try_check_user_instance_method(
                        base,
                        base_ty,
                        method,
                        type_args,
                        args,
                        call_span,
                        expected,
                        in_error_handler,
                    )
                    .unwrap_or_else(|| {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Byte` has no method `{}`", method),
                        ));
                        Type::Unknown
                    }),
            },

            Type::Float => match method {
                "to_str" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Float.to_str", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Float.to_str", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                "sqrt" | "abs" | "floor" | "ceil" | "round" | "exp" | "log" | "sin" | "cos"
                | "tan" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity(&format!("Float.{}", method), 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count(&format!("Float.{}", method), 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Float
                }
                "pow" | "min" | "max" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity(&format!("Float.{}", method), 0, type_args.len(), call_span);
                    }
                    if self.expect_arg_count(&format!("Float.{}", method), 1, args.len(), call_span) {
                        let ty = self.check_expr(&args[0], Some(&Type::Float));
                        self.expect_type(
                            &ty,
                            &Type::Float,
                            args[0].span,
                            &format!("`Float.{}` expects `Float`", method),
                        );
                    } else {
                        self.check_args_fallback(args);
                    }
                    Type::Float
                }
                "is_nan" | "is_inf" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity(&format!("Float.{}", method), 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count(&format!("Float.{}", method), 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Bool
                }
                _ => self
                    .try_check_user_instance_method(
                        base,
                        base_ty,
                        method,
                        type_args,
                        args,
                        call_span,
                        expected,
                        in_error_handler,
                    )
                    .unwrap_or_else(|| {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Float` has no method `{}`", method),
                        ));
                        Type::Unknown
                    }),
            },

            Type::Bool => match method {
                "to_str" => {
                    if !type_args.is_empty() {
                        self.expect_type_arity("Bool.to_str", 0, type_args.len(), call_span);
                    }
                    if !self.expect_arg_count("Bool.to_str", 0, args.len(), call_span) {
                        self.check_args_fallback(args);
                    }
                    Type::Str
                }
                _ => self
                    .try_check_user_instance_method(
                        base,
                        base_ty,
                        method,
                        type_args,
                        args,
                        call_span,
                        expected,
                        in_error_handler,
                    )
                    .unwrap_or_else(|| {
                        self.check_args_fallback(args);
                        self.diags.push(Diagnostic::error(
                            "E0102",
                            "unknown-method",
                            call_span,
                            format!("`Bool` has no method `{}`", method),
                        ));
                        Type::Unknown
                    }),
            },

            Type::Unknown => {
                self.check_args_fallback(args);
                Type::Unknown
            }

            other => self
                .try_check_user_instance_method(
                    base,
                    other,
                    method,
                    type_args,
                    args,
                    call_span,
                    expected,
                    in_error_handler,
                )
                .unwrap_or_else(|| {
                    if let Some(field_ty) = self.lookup_struct_field_type(other, method) {
                        if matches!(field_ty, Type::Fn { .. } | Type::Unknown) {
                            return self.check_fn_value_call(
                                &field_ty,
                                call_span,
                                type_args,
                                args,
                                call_span,
                            );
                        }
                    }
                    self.check_args_fallback(args);
                    self.diags.push(Diagnostic::error(
                        "E0204",
                        "unknown-method",
                        call_span,
                        format!("type `{}` has no method `{}`", other.display_name(), method),
                    ));
                    Type::Unknown
                }),
        }
    }

    fn lookup_struct_field_type(&self, ty: &Type, field_name: &str) -> Option<Type> {
        match ty {
            Type::Struct(sname) => self.checked.structs.get(sname).and_then(|info| {
                info.fields
                    .iter()
                    .find(|(n, _)| n == field_name)
                    .map(|(_, t)| t.clone())
            }),
            Type::GenericStruct(sname, type_args) => {
                self.checked.structs.get(sname).and_then(|info| {
                    info.fields
                        .iter()
                        .find(|(n, _)| n == field_name)
                        .map(|(_, t)| {
                            let subst = Self::build_subst(&info.type_params, type_args);
                            Self::subst_type(t, &subst)
                        })
                })
            }
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn try_check_user_instance_method(
        &mut self,
        base: &Expr,
        base_ty: &Type,
        method: &str,
        type_args: &[TypeExpr],
        args: &[Expr],
        call_span: Span,
        expected: Option<&Type>,
        in_error_handler: bool,
    ) -> Option<Type> {
        let type_name = Self::impl_target_name(base_ty)?;
        let key = (type_name.clone(), method.to_string());
        let sig = self.checked.methods.get(&key)?.clone();

        match sig.self_mode {
            None => {
                self.check_args_fallback(args);
                self.diags.push(Diagnostic::error(
                    "E0204",
                    "associated-fn-not-method",
                    call_span,
                    format!(
                        "`{}.{}` is an associated function; call it as `{}.{}(...)`",
                        type_name, method, type_name, method
                    ),
                ));
                return Some(Type::Unknown);
            }
            Some(SelfMode::Mut) => {
                self.verify_mutable_receiver(base, method);
            }
            Some(SelfMode::Borrow) => {}
        }

        let mut subst = HashMap::new();
        if let Some((_, target_ty)) = self.method_impl_info.get(&key).cloned() {
            self.unify_type(&target_ty, base_ty, &mut subst);
            subst.insert("Self".into(), base_ty.clone());
        }

        let ret = self.check_sig_call(
            &sig,
            &[],
            &subst,
            type_args,
            args,
            call_span,
            expected,
            in_error_handler,
        );
        self.record_method_target(call_span, &type_name, method);
        Some(ret)
    }

    fn check_refined_constructor(
        &mut self,
        type_name: &str,
        args: &[Expr],
        call_span: Span,
    ) -> Type {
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
                    self.emit_runtime_refinement_error(type_name, call_span);
                }
            } else if root_base == Type::Int32 {
                if let Some(val) = Self::eval_const_int32(arg) {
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
                    self.emit_runtime_refinement_error(type_name, call_span);
                }
            } else if root_base == Type::Byte {
                if let Some(val) = Self::eval_const_byte(arg) {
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
                    self.emit_runtime_refinement_error(type_name, call_span);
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
                    self.emit_runtime_refinement_error(type_name, call_span);
                }
            } else {
                self.emit_runtime_refinement_error(type_name, call_span);
            }
        }

        ret_ty
    }

    fn emit_runtime_refinement_error(&mut self, type_name: &str, call_span: Span) {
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

    fn eval_const_int32(expr: &Expr) -> Option<i64> {
        match &expr.kind {
            ExprKind::Call {
                callee,
                type_args,
                args,
            } if type_args.is_empty() && args.len() == 1 => {
                if let ExprKind::Ident(name) = &callee.kind {
                    if name == "Int32" {
                        return Self::eval_const_int(&args[0]);
                    }
                }
                None
            }
            ExprKind::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => Self::eval_const_int32(inner).and_then(|v| v.checked_neg()),
            _ => None,
        }
    }

    fn eval_const_byte(expr: &Expr) -> Option<i64> {
        match &expr.kind {
            ExprKind::Call {
                callee,
                type_args,
                args,
            } if type_args.is_empty() && args.len() == 1 => {
                if let ExprKind::Ident(name) = &callee.kind {
                    if name == "Byte" {
                        return Self::eval_const_int(&args[0]);
                    }
                }
                None
            }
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

    fn is_non_zero_refined(&self, ty: &Type, expected_base: &Type) -> bool {
        let Type::Distinct(name) = ty else {
            return false;
        };
        let Some(info) = self.checked.type_aliases.get(name) else {
            return false;
        };
        if self.resolve_base_including_alias(&info.base) != *expected_base {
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
        if matches!(op, BinOp::In | BinOp::NotIn) {
            let op_name = if op == BinOp::In { "in" } else { "not in" };
            let rty = self.check_expr(right, None);
            let expected_elem = match &rty {
                Type::List(inner) | Type::Set(inner) => Some(inner.as_ref()),
                Type::Map(k, _) => Some(k.as_ref()),
                Type::Str => Some(&Type::Str),
                _ => None,
            };
            let lty = self.check_expr(left, expected_elem);
            match &rty {
                Type::List(inner) | Type::Set(inner) => {
                    self.expect_type(
                        &lty,
                        inner,
                        left.span,
                        &format!("`{}` element type mismatch", op_name),
                    );
                }
                Type::Map(k, _) => {
                    self.expect_type(
                        &lty,
                        k,
                        left.span,
                        &format!("`{}` key type mismatch", op_name),
                    );
                }
                Type::Str => {
                    self.expect_type(
                        &lty,
                        &Type::Str,
                        left.span,
                        &format!("`{}` substring must have type `Str`", op_name),
                    );
                }
                Type::Unknown => {}
                other => {
                    self.diags.push(
                        Diagnostic::error(
                            "E0204",
                            "type-mismatch",
                            right.span,
                            format!(
                                "cannot use `{}` on container of type `{}`",
                                op_name,
                                other.display_name()
                            ),
                        )
                        .with_hint("`in` supports `List[T]`, `Map[K, V]`, `Set[T]`, and `Str`"),
                    );
                }
            }
            return Type::Bool;
        }

        let lty = self.check_expr(left, None);

        if let Some((trait_name, method_name)) = match op {
            BinOp::Add => Some(("Add", "add")),
            BinOp::Sub => Some(("Sub", "sub")),
            BinOp::Mul => Some(("Mul", "mul")),
            BinOp::Div => Some(("Div", "div")),
            _ => None,
        } {
            if let Some(tname) = Self::impl_target_name(&lty) {
                if self
                    .checked
                    .trait_impls
                    .contains(&(tname.clone(), trait_name.to_string()))
                {
                    let key = (tname.clone(), method_name.to_string());
                    if let Some(sig) = self.checked.methods.get(&key).cloned() {
                        if sig.self_mode == Some(SelfMode::Borrow) {
                            let mut subst = HashMap::new();
                            if let Some((_, target_ty)) = self.method_impl_info.get(&key).cloned() {
                                self.unify_type(&target_ty, &lty, &mut subst);
                            }
                            subst.insert("Self".into(), lty.clone());
                            let ret = self.check_sig_call(
                                &sig,
                                &[],
                                &subst,
                                &[],
                                std::slice::from_ref(right),
                                span,
                                None,
                                false,
                            );
                            self.record_method_target(span, &tname, method_name);
                            return ret;
                        }
                    }
                }
            }
        }

        let rty = self.check_expr(right, Some(&lty));

        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                if lty == Type::Unknown || rty == Type::Unknown {
                    return Type::Unknown;
                }
                if lty == Type::Int && rty == Type::Int {
                    return Type::Int;
                }
                if lty == Type::Int32 && rty == Type::Int32 {
                    return Type::Int32;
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
                            "`%` is only supported on `Int` and `Int32`, not `Float`",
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

                // Int division/modulo
                let left_is_int = lty == Type::Int;
                let right_is_int = rty == Type::Int;
                let right_is_nonzero_int = self.is_non_zero_refined(&rty, &Type::Int);

                if left_is_int && (right_is_int || right_is_nonzero_int) {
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
                    } else if !right_is_nonzero_int {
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

                // Int32 division/modulo
                let left_is_int32 = lty == Type::Int32;
                let right_is_int32 = rty == Type::Int32;
                let right_is_nonzero_int32 = self.is_non_zero_refined(&rty, &Type::Int32);

                if left_is_int32 && (right_is_int32 || right_is_nonzero_int32) {
                    if let Some(val) = Self::eval_const_int32(right) {
                        if val == 0 {
                            self.diags.push(
                                Diagnostic::error(
                                    "E0303",
                                    "unsafe-division",
                                    right.span,
                                    "division by literal `0`",
                                )
                                .with_hint("use a non-zero `Int32` divisor"),
                            );
                        }
                    } else if !right_is_nonzero_int32 {
                        self.diags.push(
                            Diagnostic::error(
                                "E0303",
                                "unsafe-division",
                                span,
                                "potentially unsafe `Int32` division/modulo by unverified `Int32`",
                            )
                            .with_hint(
                                "use a non-zero `Int32` literal or refine the divisor with `distinct Int32 where it != 0`",
                            ),
                        );
                    }
                    return Type::Int32;
                }

                self.emit_numeric_op_error(op, &lty, &rty, span);
                Type::Unknown
            }

            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
                if lty == Type::Unknown || rty == Type::Unknown {
                    return Type::Unknown;
                }
                if lty == rty && matches!(lty, Type::Int | Type::Int32 | Type::Byte) {
                    return lty;
                }
                self.emit_numeric_op_error(op, &lty, &rty, span);
                Type::Unknown
            }

            BinOp::In | BinOp::NotIn => unreachable!(),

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
                    if let Some(hint) = Self::coercion_hint(&lty, &rty) {
                        diag = diag.with_hint(hint);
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
                            | (Type::Int32, Type::Int32)
                            | (Type::Byte, Type::Byte)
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
                        if let Some(hint) = Self::coercion_hint(&lty, &rty) {
                            diag = diag.with_hint(hint);
                        } else if matches!(lty, Type::Distinct(_)) || matches!(rty, Type::Distinct(_))
                        {
                            diag = diag.with_hint(
                                "use `.value` to unwrap `distinct` types before ordering",
                            );
                        }
                        self.diags.push(diag);
                    }
                }
                Type::Bool
            }

            BinOp::And | BinOp::Or => {
                self.expect_type(
                    &lty,
                    &Type::Bool,
                    left.span,
                    "logical operator requires `Bool`",
                );
                self.expect_type(
                    &rty,
                    &Type::Bool,
                    right.span,
                    "logical operator requires `Bool`",
                );
                Type::Bool
            }
        }
    }

    fn coercion_hint(a: &Type, b: &Type) -> Option<&'static str> {
        let is_num = |t: &Type| matches!(t, Type::Int | Type::Int32 | Type::Byte | Type::Float);
        if is_num(a) && is_num(b) && a != b {
            Some("Monster has zero implicit numeric coercions; convert explicitly using `Float.from_int(...)`, `Int32.from_int(...)`, `Int32.to_int(...)`, `Byte.from_int(...)`, or `Byte.to_int(...)`")
        } else {
            None
        }
    }

    fn emit_numeric_op_error(&mut self, op: BinOp, lty: &Type, rty: &Type, span: Span) {
        let op_str = match op {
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
        if let Some(hint) = Self::coercion_hint(lty, rty) {
            diag = diag.with_hint(hint);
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
                .with_hint(
                    "`requires` and `ensures` contracts must be pure and cannot use capabilities",
                ),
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
                format!(
                    "function `{}` uses capability `{}` without declaring `uses ({})`",
                    fn_label, cap, cap
                ),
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
                    self.expect_type(
                        &ty,
                        &Type::Int,
                        ov.args[0].span,
                        "`Clock.fixed` expects `Int`",
                    );
                } else {
                    self.check_args_fallback(&ov.args);
                }
                Some("Clock".to_string())
            }
            ("Env", "mock") => {
                if self.expect_arg_count("Env.mock", 2, ov.args.len(), ov.span) {
                    let t0 = self.check_expr(&ov.args[0], Some(&Type::Str));
                    self.expect_type(
                        &t0,
                        &Type::Str,
                        ov.args[0].span,
                        "`Env.mock` key must be `Str`",
                    );
                    let t1 = self.check_expr(&ov.args[1], Some(&Type::Str));
                    self.expect_type(
                        &t1,
                        &Type::Str,
                        ov.args[1].span,
                        "`Env.mock` value must be `Str`",
                    );
                } else {
                    self.check_args_fallback(&ov.args);
                }
                Some("Env".to_string())
            }
            ("Rand", "seeded") => {
                if self.expect_arg_count("Rand.seeded", 1, ov.args.len(), ov.span) {
                    let ty = self.check_expr(&ov.args[0], Some(&Type::Int));
                    self.expect_type(
                        &ty,
                        &Type::Int,
                        ov.args[0].span,
                        "`Rand.seeded` expects `Int`",
                    );
                } else {
                    self.check_args_fallback(&ov.args);
                }
                Some("Rand".to_string())
            }
            ("Net", "mock") => {
                if self.expect_arg_count("Net.mock", 2, ov.args.len(), ov.span) {
                    let t0 = self.check_expr(&ov.args[0], Some(&Type::Str));
                    self.expect_type(
                        &t0,
                        &Type::Str,
                        ov.args[0].span,
                        "`Net.mock` url must be `Str`",
                    );
                    let t1 = self.check_expr(&ov.args[1], Some(&Type::Str));
                    self.expect_type(
                        &t1,
                        &Type::Str,
                        ov.args[1].span,
                        "`Net.mock` response must be `Str`",
                    );
                } else {
                    self.check_args_fallback(&ov.args);
                }
                Some("Net".to_string())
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
                    .with_hint(
                        "supported overrides are `Clock.fixed(ms)`, `Env.mock(key, val)`, `Rand.seeded(seed)`, and `Net.mock(url, response)`",
                    ),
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
                                    format!(
                                        "expected `Option` pattern, found `{}.{}`",
                                        en, variant_name
                                    ),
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
                                        format!(
                                            "`Some` pattern expects 1 binding, found {}",
                                            bindings.len()
                                        ),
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
                                    format!(
                                        "expected `Result` pattern, found `{}.{}`",
                                        en, variant_name
                                    ),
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
                                        format!(
                                            "`Ok` pattern expects 1 binding, found {}",
                                            bindings.len()
                                        ),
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
                                        format!(
                                            "`Err` pattern expects 1 binding, found {}",
                                            bindings.len()
                                        ),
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

                    Type::Enum(ename) | Type::GenericEnum(ename, _) | Type::Error(ename) => {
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
                        let info = if matches!(scrut_ty, Type::Error(_)) {
                            self.checked.errors.get(ename).cloned()
                        } else {
                            self.checked.enums.get(ename).cloned()
                        };
                        if let Some(info) = info {
                            let subst = match scrut_ty {
                                Type::GenericEnum(_, args) => {
                                    Self::build_subst(&info.type_params, args)
                                }
                                _ => HashMap::new(),
                            };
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
                                        let sub_fty = Self::subst_type(fty, &subst);
                                        self.check_pattern(b, &sub_fty);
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
            Pattern::Tuple(subpats, span) => {
                self.record_node_type(*span, scrut_ty);
                match scrut_ty {
                    Type::Tuple(elem_tys) => {
                        if subpats.len() != elem_tys.len() {
                            self.diags.push(Diagnostic::error(
                                "E0204",
                                "pattern-arity-mismatch",
                                *span,
                                format!(
                                    "tuple pattern has {} element(s), expected {}",
                                    subpats.len(),
                                    elem_tys.len()
                                ),
                            ));
                            for sp in subpats {
                                self.check_pattern(sp, &Type::Unknown);
                            }
                        } else {
                            for (sp, et) in subpats.iter().zip(elem_tys.iter()) {
                                self.check_pattern(sp, et);
                            }
                        }
                    }
                    Type::Unknown => {
                        for sp in subpats {
                            self.check_pattern(sp, &Type::Unknown);
                        }
                    }
                    other => {
                        self.diags.push(Diagnostic::error(
                            "E0204",
                            "type-mismatch",
                            *span,
                            format!(
                                "tuple pattern cannot match value of type `{}`",
                                other.display_name()
                            ),
                        ));
                        for sp in subpats {
                            self.check_pattern(sp, &Type::Unknown);
                        }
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
            Type::Enum(ename) | Type::GenericEnum(ename, _) | Type::Error(ename) => {
                let info = if matches!(scrut_ty, Type::Error(_)) {
                    self.checked.errors.get(ename)
                } else {
                    self.checked.enums.get(ename)
                };
                let Some(info) = info else {
                    return Vec::new();
                };
                let subst = match scrut_ty {
                    Type::GenericEnum(_, args) => Self::build_subst(&info.type_params, args),
                    _ => HashMap::new(),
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
                        let sub_pats: Vec<&Pattern> =
                            matching.iter().filter_map(|b| b.first()).collect();
                        if !sub_pats.is_empty() {
                            let field_ty = Self::subst_type(&v.fields[0].1, &subst);
                            for m in self.missing_patterns(&field_ty, &sub_pats) {
                                missing.push(format!("{}.{}({})", ename, v.name, m));
                            }
                        }
                    }
                }
                missing
            }
            Type::Tuple(elem_tys) => {
                let rows: Vec<Vec<&Pattern>> = patterns
                    .iter()
                    .filter_map(|p| match p {
                        Pattern::Tuple(ps, _) if ps.len() == elem_tys.len() => {
                            Some(ps.iter().collect())
                        }
                        _ => None,
                    })
                    .collect();
                if rows.is_empty() {
                    vec![format!("({})", vec!["_"; elem_tys.len()].join(", "))]
                } else {
                    self.missing_tuple_cols(elem_tys, &rows)
                        .into_iter()
                        .take(16)
                        .map(|cols| format!("({})", cols.join(", ")))
                        .collect()
                }
            }
            Type::Unknown => Vec::new(),
            _ => vec!["_".to_string()],
        }
    }

    fn missing_tuple_cols(&self, col_tys: &[Type], rows: &[Vec<&Pattern>]) -> Vec<Vec<String>> {
        if col_tys.is_empty() {
            return if rows.is_empty() {
                vec![Vec::new()]
            } else {
                Vec::new()
            };
        }
        if rows.is_empty() {
            return vec![vec!["_".to_string(); col_tys.len()]];
        }
        let first_ty = &col_tys[0];
        let rest_tys = &col_tys[1..];
        let wildcard = Pattern::Wildcard(Span::default());
        let mut out: Vec<Vec<String>> = Vec::new();

        match first_ty {
            Type::Bool => {
                for b in [true, false] {
                    let sub_rows: Vec<Vec<&Pattern>> = rows
                        .iter()
                        .filter_map(|r| match r[0] {
                            Pattern::Bool(v, _) if *v == b => Some(r[1..].to_vec()),
                            p if Self::is_catch_all(p) => Some(r[1..].to_vec()),
                            _ => None,
                        })
                        .collect();
                    for mut m in self.missing_tuple_cols(rest_tys, &sub_rows) {
                        m.insert(0, if b { "true" } else { "false" }.to_string());
                        out.push(m);
                        if out.len() >= 16 {
                            return out;
                        }
                    }
                }
            }
            Type::Option(inner) => {
                let some_rows: Vec<Vec<&Pattern>> = rows
                    .iter()
                    .filter_map(|r| match r[0] {
                        Pattern::Variant {
                            enum_name,
                            variant_name,
                            bindings,
                            ..
                        } if enum_name.as_deref().map_or(true, |en| en == "Option")
                            && variant_name == "Some"
                            && bindings.len() == 1 =>
                        {
                            let mut nr = Vec::with_capacity(r.len());
                            nr.push(&bindings[0]);
                            nr.extend_from_slice(&r[1..]);
                            Some(nr)
                        }
                        p if Self::is_catch_all(p) => {
                            let mut nr = Vec::with_capacity(r.len());
                            nr.push(&wildcard);
                            nr.extend_from_slice(&r[1..]);
                            Some(nr)
                        }
                        _ => None,
                    })
                    .collect();
                let mut some_tys = Vec::with_capacity(col_tys.len());
                some_tys.push(inner.as_ref().clone());
                some_tys.extend_from_slice(rest_tys);
                for mut m in self.missing_tuple_cols(&some_tys, &some_rows) {
                    let inner_s = m.remove(0);
                    m.insert(0, format!("Option.Some({})", inner_s));
                    out.push(m);
                    if out.len() >= 16 {
                        return out;
                    }
                }
                let none_rows: Vec<Vec<&Pattern>> = rows
                    .iter()
                    .filter_map(|r| match r[0] {
                        Pattern::Variant {
                            enum_name,
                            variant_name,
                            ..
                        } if enum_name.as_deref().map_or(true, |en| en == "Option")
                            && variant_name == "None" =>
                        {
                            Some(r[1..].to_vec())
                        }
                        Pattern::Ident(n, _) if n == "None" => Some(r[1..].to_vec()),
                        p if Self::is_catch_all(p) => Some(r[1..].to_vec()),
                        _ => None,
                    })
                    .collect();
                for mut m in self.missing_tuple_cols(rest_tys, &none_rows) {
                    m.insert(0, "Option.None".to_string());
                    out.push(m);
                    if out.len() >= 16 {
                        return out;
                    }
                }
            }
            Type::Result(ok, err) => {
                for (vname, inner_ty) in [("Ok", ok.as_ref()), ("Err", err.as_ref())] {
                    let sub_rows: Vec<Vec<&Pattern>> = rows
                        .iter()
                        .filter_map(|r| match r[0] {
                            Pattern::Variant {
                                enum_name,
                                variant_name,
                                bindings,
                                ..
                            } if enum_name.as_deref().map_or(true, |en| en == "Result")
                                && variant_name == vname
                                && bindings.len() == 1 =>
                            {
                                let mut nr = Vec::with_capacity(r.len());
                                nr.push(&bindings[0]);
                                nr.extend_from_slice(&r[1..]);
                                Some(nr)
                            }
                            p if Self::is_catch_all(p) => {
                                let mut nr = Vec::with_capacity(r.len());
                                nr.push(&wildcard);
                                nr.extend_from_slice(&r[1..]);
                                Some(nr)
                            }
                            _ => None,
                        })
                        .collect();
                    let mut sub_tys = Vec::with_capacity(col_tys.len());
                    sub_tys.push(inner_ty.clone());
                    sub_tys.extend_from_slice(rest_tys);
                    for mut m in self.missing_tuple_cols(&sub_tys, &sub_rows) {
                        let inner_s = m.remove(0);
                        m.insert(0, format!("Result.{}({})", vname, inner_s));
                        out.push(m);
                        if out.len() >= 16 {
                            return out;
                        }
                    }
                }
            }
            Type::Tuple(sub_tys) => {
                let k = sub_tys.len();
                let sub_rows: Vec<Vec<&Pattern>> = rows
                    .iter()
                    .filter_map(|r| match r[0] {
                        Pattern::Tuple(ps, _) if ps.len() == k => {
                            let mut nr: Vec<&Pattern> = ps.iter().collect();
                            nr.extend_from_slice(&r[1..]);
                            Some(nr)
                        }
                        p if Self::is_catch_all(p) => {
                            let mut nr = vec![&wildcard; k];
                            nr.extend_from_slice(&r[1..]);
                            Some(nr)
                        }
                        _ => None,
                    })
                    .collect();
                let mut flat_tys = sub_tys.clone();
                flat_tys.extend_from_slice(rest_tys);
                for mut m in self.missing_tuple_cols(&flat_tys, &sub_rows) {
                    let tup_cols: Vec<String> = m.drain(..k).collect();
                    m.insert(0, format!("({})", tup_cols.join(", ")));
                    out.push(m);
                    if out.len() >= 16 {
                        return out;
                    }
                }
            }
            Type::Enum(ename) | Type::GenericEnum(ename, _) | Type::Error(ename) => {
                let info = if matches!(first_ty, Type::Error(_)) {
                    self.checked.errors.get(ename)
                } else {
                    self.checked.enums.get(ename)
                };
                if let Some(info) = info {
                    let subst = match first_ty {
                        Type::GenericEnum(_, args) => Self::build_subst(&info.type_params, args),
                        _ => HashMap::new(),
                    };
                    for v in &info.variants {
                        let k = v.fields.len();
                        let sub_rows: Vec<Vec<&Pattern>> = rows
                            .iter()
                            .filter_map(|r| match r[0] {
                                Pattern::Variant {
                                    enum_name,
                                    variant_name,
                                    bindings,
                                    ..
                                } if enum_name.as_deref().map_or(true, |en| en == ename)
                                    && variant_name == &v.name
                                    && bindings.len() == k =>
                                {
                                    let mut nr: Vec<&Pattern> = bindings.iter().collect();
                                    nr.extend_from_slice(&r[1..]);
                                    Some(nr)
                                }
                                Pattern::Ident(n, _) if k == 0 && n == &v.name => {
                                    Some(r[1..].to_vec())
                                }
                                p if Self::is_catch_all(p) => {
                                    let mut nr = vec![&wildcard; k];
                                    nr.extend_from_slice(&r[1..]);
                                    Some(nr)
                                }
                                _ => None,
                            })
                            .collect();
                        let mut sub_tys: Vec<Type> = v
                            .fields
                            .iter()
                            .map(|(_, fty)| Self::subst_type(fty, &subst))
                            .collect();
                        sub_tys.extend_from_slice(rest_tys);
                        for mut m in self.missing_tuple_cols(&sub_tys, &sub_rows) {
                            if k == 0 {
                                m.insert(0, format!("{}.{}", ename, v.name));
                            } else {
                                let v_cols: Vec<String> = m.drain(..k).collect();
                                m.insert(0, format!("{}.{}({})", ename, v.name, v_cols.join(", ")));
                            }
                            out.push(m);
                            if out.len() >= 16 {
                                return out;
                            }
                        }
                    }
                }
            }
            Type::Unknown => {}
            _ => {
                let catch_rows: Vec<Vec<&Pattern>> = rows
                    .iter()
                    .filter(|r| Self::is_catch_all(r[0]))
                    .map(|r| r[1..].to_vec())
                    .collect();
                for mut m in self.missing_tuple_cols(rest_tys, &catch_rows) {
                    m.insert(0, "_".to_string());
                    out.push(m);
                    if out.len() >= 16 {
                        return out;
                    }
                }
            }
        }
        out
    }

    // -------------------------------------------------------------------------
    // Type Compatibility, Generics, JSON & Task Helpers
    // -------------------------------------------------------------------------

    fn build_subst(
        type_params: &[(String, Option<String>)],
        args: &[Type],
    ) -> HashMap<String, Type> {
        let mut subst = HashMap::new();
        for ((name, _), arg) in type_params.iter().zip(args.iter()) {
            subst.insert(name.clone(), arg.clone());
        }
        subst
    }

    fn subst_type(ty: &Type, subst: &HashMap<String, Type>) -> Type {
        if subst.is_empty() {
            return ty.clone();
        }
        match ty {
            Type::TypeParam(name) => subst.get(name).cloned().unwrap_or_else(|| ty.clone()),
            Type::List(t) => Type::List(Box::new(Self::subst_type(t, subst))),
            Type::Tuple(elems) => Type::Tuple(
                elems
                    .iter()
                    .map(|e| Self::subst_type(e, subst))
                    .collect(),
            ),
            Type::Set(t) => Type::Set(Box::new(Self::subst_type(t, subst))),
            Type::Option(t) => Type::Option(Box::new(Self::subst_type(t, subst))),
            Type::Task(t) => Type::Task(Box::new(Self::subst_type(t, subst))),
            Type::Map(k, v) => Type::Map(
                Box::new(Self::subst_type(k, subst)),
                Box::new(Self::subst_type(v, subst)),
            ),
            Type::Result(ok, err) => Type::Result(
                Box::new(Self::subst_type(ok, subst)),
                Box::new(Self::subst_type(err, subst)),
            ),
            Type::Fn { params, ret } => Type::Fn {
                params: params.iter().map(|p| Self::subst_type(p, subst)).collect(),
                ret: Box::new(Self::subst_type(ret, subst)),
            },
            Type::GenericStruct(name, args) => Type::GenericStruct(
                name.clone(),
                args.iter().map(|a| Self::subst_type(a, subst)).collect(),
            ),
            Type::GenericEnum(name, args) => Type::GenericEnum(
                name.clone(),
                args.iter().map(|a| Self::subst_type(a, subst)).collect(),
            ),
            _ => ty.clone(),
        }
    }

    fn has_unresolved_type_param(ty: &Type) -> bool {
        match ty {
            Type::TypeParam(_) => true,
            Type::List(t) | Type::Set(t) | Type::Option(t) | Type::Task(t) => {
                Self::has_unresolved_type_param(t)
            }
            Type::Tuple(elems) => elems.iter().any(Self::has_unresolved_type_param),
            Type::Map(k, v) | Type::Result(k, v) => {
                Self::has_unresolved_type_param(k) || Self::has_unresolved_type_param(v)
            }
            Type::Fn { params, ret } => {
                params.iter().any(Self::has_unresolved_type_param)
                    || Self::has_unresolved_type_param(ret)
            }
            Type::GenericStruct(_, args) | Type::GenericEnum(_, args) => {
                args.iter().any(Self::has_unresolved_type_param)
            }
            _ => false,
        }
    }

    fn unify_type(&self, pattern: &Type, actual: &Type, subst: &mut HashMap<String, Type>) {
        if *actual == Type::Unknown {
            return;
        }
        match (pattern, actual) {
            (Type::TypeParam(name), _) => {
                subst.entry(name.clone()).or_insert_with(|| actual.clone());
            }
            (Type::List(p), Type::List(a))
            | (Type::Set(p), Type::Set(a))
            | (Type::Option(p), Type::Option(a))
            | (Type::Task(p), Type::Task(a)) => {
                self.unify_type(p, a, subst);
            }
            (Type::Tuple(ps), Type::Tuple(as_)) if ps.len() == as_.len() => {
                for (p, a) in ps.iter().zip(as_.iter()) {
                    self.unify_type(p, a, subst);
                }
            }
            (Type::Map(pk, pv), Type::Map(ak, av)) => {
                self.unify_type(pk, ak, subst);
                self.unify_type(pv, av, subst);
            }
            (Type::Result(po, pe), Type::Result(ao, ae)) => {
                self.unify_type(po, ao, subst);
                self.unify_type(pe, ae, subst);
            }
            (Type::Fn { params: pp, ret: pr }, Type::Fn { params: ap, ret: ar })
                if pp.len() == ap.len() =>
            {
                for (p, a) in pp.iter().zip(ap.iter()) {
                    self.unify_type(p, a, subst);
                }
                self.unify_type(pr, ar, subst);
            }
            (Type::GenericStruct(pn, pa), Type::GenericStruct(an, aa))
            | (Type::GenericEnum(pn, pa), Type::GenericEnum(an, aa))
                if pn == an && pa.len() == aa.len() =>
            {
                for (p, a) in pa.iter().zip(aa.iter()) {
                    self.unify_type(p, a, subst);
                }
            }
            _ => {}
        }
    }

    fn is_valid_json_type(&self, ty: &Type, visited: &mut HashSet<String>) -> bool {
        match ty {
            Type::Int | Type::Int32 | Type::Byte | Type::Float | Type::Bool | Type::Str => true,
            Type::List(inner) | Type::Option(inner) => self.is_valid_json_type(inner, visited),
            Type::Map(k, v) => {
                matches!(self.checked.resolve_base_type(k), Type::Str)
                    && self.is_valid_json_type(v, visited)
            }
            Type::Distinct(name) => {
                let base = self.checked.resolve_base_type(ty);
                if matches!(base, Type::Distinct(ref n) if n == name) {
                    false
                } else {
                    self.is_valid_json_type(&base, visited)
                }
            }
            Type::Struct(name) => {
                if !visited.insert(format!("struct:{}", name)) {
                    return true;
                }
                let Some(info) = self.checked.structs.get(name) else {
                    return false;
                };
                info.fields
                    .iter()
                    .all(|(_, fty)| self.is_valid_json_type(fty, visited))
            }
            Type::GenericStruct(name, args) => {
                if args.iter().any(|a| !self.is_valid_json_type(a, visited)) {
                    return false;
                }
                let Some(info) = self.checked.structs.get(name) else {
                    return false;
                };
                let subst = Self::build_subst(&info.type_params, args);
                info.fields.iter().all(|(_, fty)| {
                    let st = Self::subst_type(fty, &subst);
                    self.is_valid_json_type(&st, visited)
                })
            }
            Type::Enum(name) => {
                if !visited.insert(format!("enum:{}", name)) {
                    return true;
                }
                let Some(info) = self.checked.enums.get(name) else {
                    return false;
                };
                info.variants.iter().all(|v| {
                    v.fields
                        .iter()
                        .all(|(_, fty)| self.is_valid_json_type(fty, visited))
                })
            }
            Type::GenericEnum(name, args) => {
                if args.iter().any(|a| !self.is_valid_json_type(a, visited)) {
                    return false;
                }
                let Some(info) = self.checked.enums.get(name) else {
                    return false;
                };
                let subst = Self::build_subst(&info.type_params, args);
                info.variants.iter().all(|v| {
                    v.fields.iter().all(|(_, fty)| {
                        let st = Self::subst_type(fty, &subst);
                        self.is_valid_json_type(&st, visited)
                    })
                })
            }
            Type::TypeParam(_)
            | Type::Task(_)
            | Type::Error(_)
            | Type::Result(_, _)
            | Type::Set(_)
            | Type::DbConn
            | Type::TcpConn
            | Type::TcpListener
            | Type::Fn { .. }
            | Type::Unit
            | Type::Unknown => false,
        }
    }

    fn contains_task_type(&self, ty: &Type) -> bool {
        let mut visited = HashSet::new();
        self.contains_task_type_inner(ty, &mut visited)
    }

    fn contains_task_type_inner(&self, ty: &Type, visited: &mut HashSet<String>) -> bool {
        match ty {
            Type::Task(_) => true,
            Type::List(t) | Type::Set(t) | Type::Option(t) => {
                self.contains_task_type_inner(t, visited)
            }
            Type::Tuple(elems) => elems
                .iter()
                .any(|e| self.contains_task_type_inner(e, visited)),
            Type::Map(k, v) | Type::Result(k, v) => {
                self.contains_task_type_inner(k, visited)
                    || self.contains_task_type_inner(v, visited)
            }
            Type::GenericStruct(name, args) => {
                if args
                    .iter()
                    .any(|a| self.contains_task_type_inner(a, visited))
                {
                    return true;
                }
                if let Some(info) = self.checked.structs.get(name) {
                    let subst = Self::build_subst(&info.type_params, args);
                    return info.fields.iter().any(|(_, fty)| {
                        let st = Self::subst_type(fty, &subst);
                        self.contains_task_type_inner(&st, visited)
                    });
                }
                false
            }
            Type::GenericEnum(name, args) => {
                if args
                    .iter()
                    .any(|a| self.contains_task_type_inner(a, visited))
                {
                    return true;
                }
                if let Some(info) = self.checked.enums.get(name) {
                    let subst = Self::build_subst(&info.type_params, args);
                    return info.variants.iter().any(|v| {
                        v.fields.iter().any(|(_, fty)| {
                            let st = Self::subst_type(fty, &subst);
                            self.contains_task_type_inner(&st, visited)
                        })
                    });
                }
                false
            }
            Type::Struct(name) => {
                if !visited.insert(name.clone()) {
                    return false;
                }
                self.checked.structs.get(name).map_or(false, |info| {
                    info.fields
                        .iter()
                        .any(|(_, fty)| self.contains_task_type_inner(fty, visited))
                })
            }
            _ => false,
        }
    }

    fn types_compatible(&self, actual: &Type, expected: &Type) -> bool {
        if *actual == Type::Unknown || *expected == Type::Unknown {
            return true;
        }
        match (actual, expected) {
            (Type::List(a), Type::List(b))
            | (Type::Set(a), Type::Set(b))
            | (Type::Option(a), Type::Option(b))
            | (Type::Task(a), Type::Task(b)) => self.types_compatible(a, b),
            (Type::Tuple(a), Type::Tuple(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .zip(b.iter())
                        .all(|(x, y)| self.types_compatible(x, y))
            }
            (Type::Map(ak, av), Type::Map(bk, bv)) => {
                self.types_compatible(ak, bk) && self.types_compatible(av, bv)
            }
            (Type::Result(a1, a2), Type::Result(b1, b2)) => {
                self.types_compatible(a1, b1) && self.types_compatible(a2, b2)
            }
            (Type::Fn { params: ap, ret: ar }, Type::Fn { params: bp, ret: br }) => {
                ap.len() == bp.len()
                    && ap
                        .iter()
                        .zip(bp.iter())
                        .all(|(a, b)| self.types_compatible(a, b))
                    && self.types_compatible(ar, br)
            }
            (Type::GenericStruct(na, aa), Type::GenericStruct(nb, ab))
            | (Type::GenericEnum(na, aa), Type::GenericEnum(nb, ab)) => {
                na == nb
                    && aa.len() == ab.len()
                    && aa
                        .iter()
                        .zip(ab.iter())
                        .all(|(a, b)| self.types_compatible(a, b))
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
        if let Some(hint) = Self::coercion_hint(actual, expected) {
            diag = diag.with_hint(hint);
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
                format!(
                    "`{}` expects {} argument(s), found {}",
                    name, expected, actual
                ),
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

    fn check_expected_args(
        &mut self,
        call_name: &str,
        expected: &[(&str, Type)],
        args: &[Expr],
        call_span: Span,
    ) {
        if self.expect_arg_count(call_name, expected.len(), args.len(), call_span) {
            for (arg, (label, exp_ty)) in args.iter().zip(expected.iter()) {
                let actual = self.check_expr(arg, Some(exp_ty));
                self.expect_type(
                    &actual,
                    exp_ty,
                    arg.span,
                    &format!("`{}` expects `{}` for `{}`", call_name, exp_ty.display_name(), label),
                );
            }
        } else {
            self.check_args_fallback(args);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Field, ImportDecl, Param, TraitMethod};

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
                type_args: vec![],
                args,
            },
            id,
        )
    }

    fn call_generic(callee: Expr, type_args: Vec<TypeExpr>, args: Vec<Expr>, id: usize) -> Expr {
        e(
            ExprKind::Call {
                callee: Box::new(callee),
                type_args,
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

    fn param(name: &str, is_mut: bool, ty: TypeExpr, id: usize) -> Param {
        Param {
            name: name.into(),
            is_mut,
            ty,
            span: sp(id),
        }
    }

    fn self_param(is_mut: bool, id: usize) -> Param {
        Param {
            name: "self".into(),
            is_mut,
            ty: TypeExpr::Unit(sp(id)),
            span: sp(id),
        }
    }

    fn simple_fn_decl(
        name: &str,
        params: Vec<(&str, TypeExpr, usize)>,
        ret_type: Option<TypeExpr>,
        err_type: Option<TypeExpr>,
        uses: Vec<&str>,
        stmts: Vec<Stmt>,
        id: usize,
    ) -> FnDecl {
        FnDecl {
            is_pub: false,
            name: name.into(),
            type_params: vec![],
            params: params
                .into_iter()
                .map(|(n, ty, pid)| Param {
                    name: n.into(),
                    is_mut: false,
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
        }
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
        Item::Fn(simple_fn_decl(name, params, ret_type, err_type, uses, stmts, id))
    }

    fn has_code(diags: &DiagnosticBag, code: &str) -> bool {
        diags.items.iter().any(|d| d.code == code)
    }

    #[test]
    fn test_duplicate_declarations_e0101() {
        let prog = Program {
            items: vec![
                Item::Struct(StructDecl {
                    is_pub: false,
                    name: "User".into(),
                    type_params: vec![],
                    fields: vec![Field {
                        name: "id".into(),
                        ty: te("Int", 2),
                        span: sp(2),
                    }],
                    span: sp(1),
                }),
                Item::Enum(EnumDecl {
                    is_pub: false,
                    name: "User".into(),
                    type_params: vec![],
                    variants: vec![],
                    span: sp(3),
                }),
                Item::TypeAlias(TypeAliasDecl {
                    is_pub: false,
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
                    is_pub: false,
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
                    is_pub: false,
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
                            value: call(
                                ident("UserId", 7),
                                vec![e(ExprKind::Str("u1".into()), 8)],
                                9,
                            ),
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
                            vec![
                                call(field(ident("raw", 16), "len", 17), vec![], 18),
                                call(
                                    field(ident("Str", 19), "len", 20),
                                    vec![e(ExprKind::Str("u1".into()), 21)],
                                    22,
                                ),
                            ],
                            23,
                        )),
                        Stmt::Return {
                            value: Some(call(
                                field(ident("Float", 24), "from_int", 25),
                                vec![ident("n", 26)],
                                27,
                            )),
                            span: sp(28),
                        },
                    ],
                    3,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert!(!diags.has_errors(), "unexpected errors: {:?}", diags.items);
        assert_eq!(
            checked.node_types.get(&Checker::span_key(sp(10))),
            Some(&Type::Distinct("UserId".into()))
        );
    }

    #[test]
    fn test_refinements_e0301_e0302_and_parse() {
        let prog = Program {
            items: vec![
                Item::TypeAlias(TypeAliasDecl {
                    is_pub: false,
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
                    is_pub: false,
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
                        Stmt::Let {
                            name: "_ok".into(),
                            mutable: false,
                            ty: None,
                            value: call(ident("Port", 10), vec![e(ExprKind::Int(8080), 11)], 12),
                            span: sp(13),
                        },
                        Stmt::Let {
                            name: "_bad_lit".into(),
                            mutable: false,
                            ty: None,
                            value: call(ident("Port", 14), vec![e(ExprKind::Int(70000), 15)], 16),
                            span: sp(17),
                        },
                        Stmt::Let {
                            name: "_bad_str".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                ident("NonEmpty", 18),
                                vec![e(ExprKind::Str("".into()), 19)],
                                20,
                            ),
                            span: sp(21),
                        },
                        Stmt::Let {
                            name: "_runtime".into(),
                            mutable: false,
                            ty: None,
                            value: call(ident("Port", 22), vec![ident("raw", 23)], 24),
                            span: sp(25),
                        },
                        Stmt::Let {
                            name: "_parsed".into(),
                            mutable: false,
                            ty: Some(te_generic(
                                "Result",
                                vec![te("Port", 26), te("Str", 27)],
                                28,
                            )),
                            value: call(
                                field(ident("Port", 29), "parse", 30),
                                vec![ident("raw", 31)],
                                32,
                            ),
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
                    is_pub: false,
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
                        Stmt::Let {
                            name: "_ok1".into(),
                            mutable: false,
                            ty: None,
                            value: bin(BinOp::Div, ident("a", 11), e(ExprKind::Int(2), 12), 13),
                            span: sp(14),
                        },
                        Stmt::Let {
                            name: "_ok2".into(),
                            mutable: false,
                            ty: None,
                            value: bin(BinOp::Div, ident("a", 15), ident("nz", 16), 17),
                            span: sp(18),
                        },
                        Stmt::Let {
                            name: "_bad1".into(),
                            mutable: false,
                            ty: None,
                            value: bin(BinOp::Div, ident("a", 19), e(ExprKind::Int(0), 20), 21),
                            span: sp(22),
                        },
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
                    is_pub: false,
                    name: "Color".into(),
                    type_params: vec![],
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
        assert_eq!(
            checked.node_types.get(&Checker::span_key(sp(22))),
            Some(&Type::Int)
        );
    }

    #[test]
    fn test_capabilities_with_override_and_errors_e0401_e0402_e0403() {
        let prog = Program {
            items: vec![
                Item::ErrorDecl(ErrorDecl {
                    is_pub: false,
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
                                    stmts: vec![
                                        Stmt::Let {
                                            name: "now".into(),
                                            mutable: false,
                                            ty: None,
                                            value: call(
                                                field(ident("Clock", 23), "now_ms", 24),
                                                vec![],
                                                25,
                                            ),
                                            span: sp(26),
                                        },
                                        Stmt::Expr(call(
                                            ident("assert_eq", 27),
                                            vec![ident("now", 28), e(ExprKind::Int(1000), 29)],
                                            30,
                                        )),
                                    ],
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
        assert_eq!(
            diags.items.len(),
            3,
            "expected exactly E0401, E0402, E0403: {:?}",
            diags.items
        );
        assert_eq!(
            checked.node_errors.get(&Checker::span_key(sp(15))),
            Some(&Type::Error("AppErr".into()))
        );
    }

    #[test]
    fn test_catch_and_null_coalesce_and_contracts() {
        let mut f = simple_fn_decl(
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
        );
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
                    Stmt::Expr(call(
                        field(ident("immut", 5), "push", 6),
                        vec![e(ExprKind::Int(2), 7)],
                        8,
                    )),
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
        let mut f = simple_fn_decl(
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
        );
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
                    (
                        "r",
                        te_generic("Result", vec![te("Int", 4), te("Str", 5)], 6),
                        7,
                    ),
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
                    is_pub: false,
                    name: "Counter".into(),
                    type_params: vec![],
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
                    is_pub: false,
                    name: "Status".into(),
                    type_params: vec![],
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
                                    type_args: vec![],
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
        assert_eq!(
            checked.node_types.get(&Checker::span_key(sp(75))),
            Some(&Type::Str)
        );
    }

    #[test]
    fn test_for_shadowing_e0201_and_neg_refinement_e0301() {
        let prog = Program {
            items: vec![
                Item::TypeAlias(TypeAliasDecl {
                    is_pub: false,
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
                                    vec![bin(
                                        BinOp::Gte,
                                        ident("i", 10),
                                        e(ExprKind::Int(0), 11),
                                        12,
                                    )],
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

    // -------------------------------------------------------------------------
    // v0.2 Tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_v02_import_noop_and_pub_flags() {
        let mut f = simple_fn_decl("helper", vec![], Some(te("Int", 2)), None, vec![], vec![
            Stmt::Return { value: Some(e(ExprKind::Int(1), 3)), span: sp(4) }
        ], 1);
        f.is_pub = true;
        let prog = Program {
            items: vec![
                Item::Import(ImportDecl {
                    path: "./other.mon".into(),
                    alias: Some("other".into()),
                    span: sp(10),
                }),
                Item::Fn(f),
            ],
        };
        let (_, diags) = check(&prog);
        assert!(!diags.has_errors(), "unexpected errors: {:?}", diags.items);
    }

    #[test]
    fn test_v02_int32_and_byte_literals_methods_and_no_coercion() {
        let prog = Program {
            items: vec![simple_fn(
                "num_types",
                vec![("x", te("Int", 2), 3)],
                None,
                None,
                vec![],
                vec![
                    // Valid Int32 and Byte literals
                    Stmt::Let {
                        name: "a".into(),
                        mutable: false,
                        ty: Some(te("Int32", 4)),
                        value: call(ident("Int32", 5), vec![e(ExprKind::Int(42), 6)], 7),
                        span: sp(8),
                    },
                    Stmt::Let {
                        name: "_b".into(),
                        mutable: false,
                        ty: Some(te("Byte", 9)),
                        value: call(ident("Byte", 10), vec![e(ExprKind::Int(255), 11)], 12),
                        span: sp(13),
                    },
                    // Out-of-range Int32 -> E0301
                    Stmt::Let {
                        name: "_bad_i32_hi".into(),
                        mutable: false,
                        ty: None,
                        value: call(ident("Int32", 14), vec![e(ExprKind::Int(2_147_483_648), 15)], 16),
                        span: sp(17),
                    },
                    // Out-of-range Byte -> E0301
                    Stmt::Let {
                        name: "_bad_byte".into(),
                        mutable: false,
                        ty: None,
                        value: call(ident("Byte", 18), vec![e(ExprKind::Int(256), 19)], 20),
                        span: sp(21),
                    },
                    // Non-literal Int32 -> E0302
                    Stmt::Let {
                        name: "_nonlit_i32".into(),
                        mutable: false,
                        ty: None,
                        value: call(ident("Int32", 22), vec![ident("x", 23)], 24),
                        span: sp(25),
                    },
                    // Non-literal Byte -> E0302
                    Stmt::Let {
                        name: "_nonlit_byte".into(),
                        mutable: false,
                        ty: None,
                        value: call(ident("Byte", 26), vec![ident("x", 27)], 28),
                        span: sp(29),
                    },
                    // Valid conversions & parse
                    Stmt::Let {
                        name: "i32_from".into(),
                        mutable: false,
                        ty: Some(te("Int32", 30)),
                        value: call(field(ident("Int32", 31), "from_int", 32), vec![ident("x", 33)], 34),
                        span: sp(35),
                    },
                    Stmt::Let {
                        name: "_as_int".into(),
                        mutable: false,
                        ty: Some(te("Int", 36)),
                        value: call(field(ident("Int32", 37), "to_int", 38), vec![ident("i32_from", 39)], 40),
                        span: sp(41),
                    },
                    Stmt::Let {
                        name: "_as_str".into(),
                        mutable: false,
                        ty: Some(te("Str", 42)),
                        value: call(field(ident("Int32", 43), "to_str", 44), vec![ident("a", 45)], 46),
                        span: sp(47),
                    },
                    Stmt::Let {
                        name: "_parsed".into(),
                        mutable: false,
                        ty: Some(te_generic("Result", vec![te("Int32", 48), te("Str", 49)], 50)),
                        value: call(field(ident("Int32", 51), "parse", 52), vec![e(ExprKind::Str("12".into()), 53)], 54),
                        span: sp(55),
                    },
                    Stmt::Let {
                        name: "bf".into(),
                        mutable: false,
                        ty: Some(te("Byte", 56)),
                        value: call(field(ident("Byte", 57), "from_int", 58), vec![ident("x", 59)], 60),
                        span: sp(61),
                    },
                    Stmt::Let {
                        name: "_bi".into(),
                        mutable: false,
                        ty: Some(te("Int", 62)),
                        value: call(field(ident("Byte", 63), "to_int", 64), vec![ident("bf", 65)], 66),
                        span: sp(67),
                    },
                    Stmt::Let {
                        name: "_bs".into(),
                        mutable: false,
                        ty: Some(te("Str", 68)),
                        value: call(field(ident("Byte", 69), "to_str", 70), vec![ident("bf", 71)], 72),
                        span: sp(73),
                    },
                    // Zero implicit coercion: Int32 + Int -> E0204, Byte == Int -> E0204
                    Stmt::Let {
                        name: "_bad_coerce1".into(),
                        mutable: false,
                        ty: None,
                        value: bin(BinOp::Add, ident("a", 74), ident("x", 75), 76),
                        span: sp(77),
                    },
                    Stmt::Let {
                        name: "_bad_coerce2".into(),
                        mutable: false,
                        ty: None,
                        value: bin(BinOp::Eq, ident("bf", 78), ident("x", 79), 80),
                        span: sp(81),
                    },
                ],
                1,
            )],
        };
        let (_, diags) = check(&prog);
        assert_eq!(diags.items.iter().filter(|d| d.code == "E0301").count(), 2);
        assert_eq!(diags.items.iter().filter(|d| d.code == "E0302").count(), 2);
        assert_eq!(diags.items.iter().filter(|d| d.code == "E0204").count(), 2);
    }

    #[test]
    fn test_v02_int32_arithmetic_and_nonzero_division_e0303() {
        let prog = Program {
            items: vec![
                Item::TypeAlias(TypeAliasDecl {
                    is_pub: false,
                    name: "NonZero32".into(),
                    distinct: true,
                    base: te("Int32", 2),
                    refinement: Some(Refinement::Predicate {
                        target: RefineTarget::It,
                        op: BinOp::Neq,
                        value: 0,
                        span: sp(3),
                    }),
                    span: sp(1),
                }),
                simple_fn(
                    "i32_math",
                    vec![
                        ("a", te("Int32", 5), 6),
                        ("b", te("Int32", 7), 8),
                        ("nz", te("NonZero32", 9), 10),
                    ],
                    Some(te("Bool", 11)),
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "sum".into(),
                            mutable: false,
                            ty: Some(te("Int32", 12)),
                            value: bin(BinOp::Add, ident("a", 13), ident("b", 14), 15),
                            span: sp(16),
                        },
                        Stmt::Let {
                            name: "_q_lit".into(),
                            mutable: false,
                            ty: Some(te("Int32", 17)),
                            value: bin(
                                BinOp::Div,
                                ident("sum", 18),
                                call(ident("Int32", 19), vec![e(ExprKind::Int(2), 20)], 21),
                                22,
                            ),
                            span: sp(23),
                        },
                        Stmt::Let {
                            name: "_q_nz".into(),
                            mutable: false,
                            ty: Some(te("Int32", 24)),
                            value: bin(BinOp::Mod, ident("a", 25), ident("nz", 26), 27),
                            span: sp(28),
                        },
                        // Division by Int32(0) -> E0303
                        Stmt::Let {
                            name: "_bad_zero".into(),
                            mutable: false,
                            ty: None,
                            value: bin(
                                BinOp::Div,
                                ident("a", 29),
                                call(ident("Int32", 30), vec![e(ExprKind::Int(0), 31)], 32),
                                33,
                            ),
                            span: sp(34),
                        },
                        // Division by unrefined Int32 -> E0303
                        Stmt::Let {
                            name: "_bad_unverified".into(),
                            mutable: false,
                            ty: None,
                            value: bin(BinOp::Div, ident("a", 35), ident("b", 36), 37),
                            span: sp(38),
                        },
                        Stmt::Return {
                            value: Some(bin(BinOp::Lt, ident("a", 39), ident("b", 40), 41)),
                            span: sp(42),
                        },
                    ],
                    4,
                ),
            ],
        };
        let (_, diags) = check(&prog);
        assert_eq!(diags.items.iter().filter(|d| d.code == "E0303").count(), 2);
        assert!(!has_code(&diags, "E0204"));
    }

    #[test]
    fn test_v02_impl_methods_associated_and_mut_self_e0203() {
        let prog = Program {
            items: vec![
                Item::Struct(StructDecl {
                    is_pub: true,
                    name: "User".into(),
                    type_params: vec![],
                    fields: vec![Field {
                        name: "name".into(),
                        ty: te("Str", 2),
                        span: sp(2),
                    }],
                    span: sp(1),
                }),
                Item::Impl(ImplDecl {
                    type_params: vec![],
                    trait_name: None,
                    target: te("User", 3),
                    methods: vec![
                        FnDecl {
                            is_pub: true,
                            name: "new".into(),
                            type_params: vec![],
                            params: vec![param("name", false, te("Str", 4), 5)],
                            ret_type: Some(te("User", 6)),
                            err_type: None,
                            uses: vec![],
                            requires: vec![],
                            ensures: vec![],
                            body: Block {
                                stmts: vec![Stmt::Return {
                                    value: Some(e(
                                        ExprKind::StructLit {
                                            name: "User".into(),
                                            type_args: vec![],
                                            fields: vec![("name".into(), ident("name", 7))],
                                        },
                                        8,
                                    )),
                                    span: sp(9),
                                }],
                                span: sp(10),
                            },
                            span: sp(11),
                        },
                        FnDecl {
                            is_pub: true,
                            name: "greet".into(),
                            type_params: vec![],
                            params: vec![self_param(false, 12)],
                            ret_type: Some(te("Str", 13)),
                            err_type: None,
                            uses: vec![],
                            requires: vec![],
                            ensures: vec![],
                            body: Block {
                                stmts: vec![Stmt::Return {
                                    value: Some(field(ident("self", 14), "name", 15)),
                                    span: sp(16),
                                }],
                                span: sp(17),
                            },
                            span: sp(18),
                        },
                        FnDecl {
                            is_pub: true,
                            name: "rename".into(),
                            type_params: vec![],
                            params: vec![self_param(true, 19), param("next", false, te("Str", 20), 21)],
                            ret_type: None,
                            err_type: None,
                            uses: vec![],
                            requires: vec![],
                            ensures: vec![],
                            body: Block {
                                stmts: vec![Stmt::Assign {
                                    target: field(ident("self", 22), "name", 23),
                                    value: ident("next", 24),
                                    span: sp(25),
                                }],
                                span: sp(26),
                            },
                            span: sp(27),
                        },
                    ],
                    span: sp(28),
                }),
                simple_fn(
                    "use_user",
                    vec![],
                    None,
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "u".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                field(ident("User", 30), "new", 31),
                                vec![e(ExprKind::Str("Alice".into()), 32)],
                                33,
                            ),
                            span: sp(34),
                        },
                        Stmt::Let {
                            name: "_g".into(),
                            mutable: false,
                            ty: Some(te("Str", 35)),
                            value: call(field(ident("u", 36), "greet", 37), vec![], 38),
                            span: sp(39),
                        },
                        // Calling mut self on immutable binding -> E0203
                        Stmt::Expr(call(
                            field(ident("u", 40), "rename", 41),
                            vec![e(ExprKind::Str("Bob".into()), 42)],
                            43,
                        )),
                        Stmt::Let {
                            name: "mu".into(),
                            mutable: true,
                            ty: None,
                            value: call(
                                field(ident("User", 44), "new", 45),
                                vec![e(ExprKind::Str("Carol".into()), 46)],
                                47,
                            ),
                            span: sp(48),
                        },
                        Stmt::Expr(call(
                            field(ident("mu", 49), "rename", 50),
                            vec![e(ExprKind::Str("Dave".into()), 51)],
                            52,
                        )),
                    ],
                    29,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert_eq!(diags.items.len(), 1, "expected 1 E0203 error, got {:?}", diags.items);
        assert!(has_code(&diags, "E0203"));
        assert_eq!(
            checked.method_targets.get(&Checker::span_key(sp(33))),
            Some(&("User".to_string(), "new".to_string()))
        );
        assert_eq!(
            checked.method_targets.get(&Checker::span_key(sp(38))),
            Some(&("User".to_string(), "greet".to_string()))
        );
        assert_eq!(
            checked.method_targets.get(&Checker::span_key(sp(52))),
            Some(&("User".to_string(), "rename".to_string()))
        );
    }

    #[test]
    fn test_v02_traits_and_impl_conformance_e0102_e0103() {
        let prog = Program {
            items: vec![
                Item::Trait(TraitDecl {
                    is_pub: true,
                    name: "Summarizable".into(),
                    methods: vec![TraitMethod {
                        name: "summarize".into(),
                        params: vec![self_param(false, 2)],
                        ret_type: Some(te("Str", 3)),
                        err_type: None,
                        uses: vec![],
                        span: sp(4),
                    }],
                    span: sp(1),
                }),
                Item::Struct(StructDecl {
                    is_pub: false,
                    name: "Good".into(),
                    type_params: vec![],
                    fields: vec![Field {
                        name: "title".into(),
                        ty: te("Str", 6),
                        span: sp(6),
                    }],
                    span: sp(5),
                }),
                Item::Struct(StructDecl {
                    is_pub: false,
                    name: "MissingMethod".into(),
                    type_params: vec![],
                    fields: vec![],
                    span: sp(7),
                }),
                Item::Struct(StructDecl {
                    is_pub: false,
                    name: "BadSig".into(),
                    type_params: vec![],
                    fields: vec![],
                    span: sp(8),
                }),
                // Good impl
                Item::Impl(ImplDecl {
                    type_params: vec![],
                    trait_name: Some("Summarizable".into()),
                    target: te("Good", 9),
                    methods: vec![FnDecl {
                        is_pub: false,
                        name: "summarize".into(),
                        type_params: vec![],
                        params: vec![self_param(false, 10)],
                        ret_type: Some(te("Str", 11)),
                        err_type: None,
                        uses: vec![],
                        requires: vec![],
                        ensures: vec![],
                        body: Block {
                            stmts: vec![Stmt::Return {
                                value: Some(field(ident("self", 12), "title", 13)),
                                span: sp(14),
                            }],
                            span: sp(15),
                        },
                        span: sp(16),
                    }],
                    span: sp(17),
                }),
                // Missing method -> E0103
                Item::Impl(ImplDecl {
                    type_params: vec![],
                    trait_name: Some("Summarizable".into()),
                    target: te("MissingMethod", 18),
                    methods: vec![],
                    span: sp(19),
                }),
                // Wrong return type + extra uses -> E0103
                Item::Impl(ImplDecl {
                    type_params: vec![],
                    trait_name: Some("Summarizable".into()),
                    target: te("BadSig", 20),
                    methods: vec![FnDecl {
                        is_pub: false,
                        name: "summarize".into(),
                        type_params: vec![],
                        params: vec![self_param(true, 21)],
                        ret_type: Some(te("Int", 22)),
                        err_type: None,
                        uses: vec!["Io".into()],
                        requires: vec![],
                        ensures: vec![],
                        body: Block {
                            stmts: vec![Stmt::Return {
                                value: Some(e(ExprKind::Int(1), 23)),
                                span: sp(24),
                            }],
                            span: sp(25),
                        },
                        span: sp(26),
                    }],
                    span: sp(27),
                }),
                // Unknown trait -> E0102
                Item::Impl(ImplDecl {
                    type_params: vec![],
                    trait_name: Some("NoSuchTrait".into()),
                    target: te("Good", 28),
                    methods: vec![],
                    span: sp(29),
                }),
            ],
        };
        let (checked, diags) = check(&prog);
        assert!(checked.traits.contains_key("Summarizable"));
        assert!(checked
            .trait_impls
            .contains(&("Good".to_string(), "Summarizable".to_string())));
        assert!(has_code(&diags, "E0102"));
        assert!(diags.items.iter().filter(|d| d.code == "E0103").count() >= 3);
    }

    #[test]
    fn test_v02_generics_inference_bounds_e0206_and_trait_calls() {
        let prog = Program {
            items: vec![
                Item::Trait(TraitDecl {
                    is_pub: false,
                    name: "Summarizable".into(),
                    methods: vec![TraitMethod {
                        name: "summarize".into(),
                        params: vec![self_param(false, 2)],
                        ret_type: Some(te("Str", 3)),
                        err_type: None,
                        uses: vec![],
                        span: sp(4),
                    }],
                    span: sp(1),
                }),
                Item::Struct(StructDecl {
                    is_pub: false,
                    name: "Article".into(),
                    type_params: vec![],
                    fields: vec![Field {
                        name: "headline".into(),
                        ty: te("Str", 6),
                        span: sp(6),
                    }],
                    span: sp(5),
                }),
                Item::Impl(ImplDecl {
                    type_params: vec![],
                    trait_name: Some("Summarizable".into()),
                    target: te("Article", 7),
                    methods: vec![FnDecl {
                        is_pub: false,
                        name: "summarize".into(),
                        type_params: vec![],
                        params: vec![self_param(false, 8)],
                        ret_type: Some(te("Str", 9)),
                        err_type: None,
                        uses: vec![],
                        requires: vec![],
                        ensures: vec![],
                        body: Block {
                            stmts: vec![Stmt::Return {
                                value: Some(field(ident("self", 10), "headline", 11)),
                                span: sp(12),
                            }],
                            span: sp(13),
                        },
                        span: sp(14),
                    }],
                    span: sp(15),
                }),
                Item::Struct(StructDecl {
                    is_pub: false,
                    name: "Box".into(),
                    type_params: vec![TypeParam {
                        name: "T".into(),
                        bound: None,
                        span: sp(16),
                    }],
                    fields: vec![Field {
                        name: "val".into(),
                        ty: te("T", 17),
                        span: sp(17),
                    }],
                    span: sp(18),
                }),
                Item::Fn(FnDecl {
                    is_pub: false,
                    name: "show".into(),
                    type_params: vec![TypeParam {
                        name: "T".into(),
                        bound: Some("Summarizable".into()),
                        span: sp(19),
                    }],
                    params: vec![param("item", false, te("T", 20), 21)],
                    ret_type: Some(te("Str", 22)),
                    err_type: None,
                    uses: vec![],
                    requires: vec![],
                    ensures: vec![],
                    body: Block {
                        stmts: vec![Stmt::Return {
                            value: Some(call(
                                field(ident("item", 23), "summarize", 24),
                                vec![],
                                25,
                            )),
                            span: sp(26),
                        }],
                        span: sp(27),
                    },
                    span: sp(28),
                }),
                simple_fn(
                    "caller",
                    vec![],
                    None,
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "art".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::StructLit {
                                    name: "Article".into(),
                                    type_args: vec![],
                                    fields: vec![(
                                        "headline".into(),
                                        e(ExprKind::Str("News".into()), 30),
                                    )],
                                },
                                31,
                            ),
                            span: sp(32),
                        },
                        // Valid generic call with trait bound (inferred T = Article)
                        Stmt::Let {
                            name: "_s".into(),
                            mutable: false,
                            ty: Some(te("Str", 33)),
                            value: call(ident("show", 34), vec![ident("art", 35)], 36),
                            span: sp(37),
                        },
                        // Invalid generic call: Int does not implement Summarizable -> E0206
                        Stmt::Let {
                            name: "_bad".into(),
                            mutable: false,
                            ty: None,
                            value: call(ident("show", 38), vec![e(ExprKind::Int(123), 39)], 40),
                            span: sp(41),
                        },
                        // Generic struct inferred + explicit
                        Stmt::Let {
                            name: "b1".into(),
                            mutable: false,
                            ty: Some(te_generic("Box", vec![te("Int", 42)], 43)),
                            value: e(
                                ExprKind::StructLit {
                                    name: "Box".into(),
                                    type_args: vec![],
                                    fields: vec![("val".into(), e(ExprKind::Int(7), 44))],
                                },
                                45,
                            ),
                            span: sp(46),
                        },
                        Stmt::Let {
                            name: "_v".into(),
                            mutable: false,
                            ty: Some(te("Int", 47)),
                            value: field(ident("b1", 48), "val", 49),
                            span: sp(50),
                        },
                    ],
                    29,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert_eq!(diags.items.len(), 1, "expected 1 E0206 error, got {:?}", diags.items);
        assert!(has_code(&diags, "E0206"));
        assert_eq!(
            checked.method_targets.get(&Checker::span_key(sp(25))),
            Some(&("T".to_string(), "summarize".to_string()))
        );
        assert_eq!(
            checked.generic_calls.get(&Checker::span_key(sp(36))),
            Some(&vec![Type::Struct("Article".into())])
        );
        assert_eq!(
            checked.generic_calls.get(&Checker::span_key(sp(45))),
            Some(&vec![Type::Int])
        );
    }

    #[test]
    fn test_v02_map_and_set_methods_and_mut_e0203() {
        let prog = Program {
            items: vec![simple_fn(
                "collections",
                vec![],
                None,
                None,
                vec![],
                vec![
                    Stmt::Let {
                        name: "m".into(),
                        mutable: true,
                        ty: Some(te_generic("Map", vec![te("Str", 2), te("Int", 3)], 4)),
                        value: call(field(ident("Map", 5), "new", 6), vec![], 7),
                        span: sp(8),
                    },
                    Stmt::Expr(call(
                        field(ident("m", 9), "set", 10),
                        vec![e(ExprKind::Str("k".into()), 11), e(ExprKind::Int(1), 12)],
                        13,
                    )),
                    Stmt::Let {
                        name: "_v".into(),
                        mutable: false,
                        ty: Some(te_generic("Option", vec![te("Int", 14)], 15)),
                        value: call(
                            field(ident("m", 16), "get", 17),
                            vec![e(ExprKind::Str("k".into()), 18)],
                            19,
                        ),
                        span: sp(20),
                    },
                    Stmt::Let {
                        name: "_ks".into(),
                        mutable: false,
                        ty: Some(te_generic("List", vec![te("Str", 21)], 22)),
                        value: call(field(ident("m", 23), "keys", 24), vec![], 25),
                        span: sp(26),
                    },
                    Stmt::Let {
                        name: "immut_s".into(),
                        mutable: false,
                        ty: None,
                        value: call_generic(
                            field(ident("Set", 27), "new", 28),
                            vec![te("Str", 29)],
                            vec![],
                            30,
                        ),
                        span: sp(31),
                    },
                    // Calling mutating insert on immutable Set -> E0203
                    Stmt::Expr(call(
                        field(ident("immut_s", 32), "insert", 33),
                        vec![e(ExprKind::Str("a".into()), 34)],
                        35,
                    )),
                    Stmt::Let {
                        name: "_has".into(),
                        mutable: false,
                        ty: Some(te("Bool", 36)),
                        value: call(
                            field(ident("immut_s", 37), "has", 38),
                            vec![e(ExprKind::Str("a".into()), 39)],
                            40,
                        ),
                        span: sp(41),
                    },
                    Stmt::Let {
                        name: "_slen".into(),
                        mutable: false,
                        ty: Some(te("Int", 42)),
                        value: call(field(ident("immut_s", 43), "len", 44), vec![], 45),
                        span: sp(46),
                    },
                ],
                1,
            )],
        };
        let (checked, diags) = check(&prog);
        assert_eq!(diags.items.len(), 1, "expected 1 E0203 error, got {:?}", diags.items);
        assert!(has_code(&diags, "E0203"));
        assert_eq!(
            checked.generic_calls.get(&Checker::span_key(sp(7))),
            Some(&vec![Type::Str, Type::Int])
        );
        assert_eq!(
            checked.generic_calls.get(&Checker::span_key(sp(30))),
            Some(&vec![Type::Str])
        );
    }

    #[test]
    fn test_v02_json_encode_decode_and_net_capability() {
        let prog = Program {
            items: vec![
                Item::Struct(StructDecl {
                    is_pub: false,
                    name: "Config".into(),
                    type_params: vec![],
                    fields: vec![Field {
                        name: "port".into(),
                        ty: te("Int32", 2),
                        span: sp(2),
                    }],
                    span: sp(1),
                }),
                simple_fn(
                    "fetch_and_parse",
                    vec![],
                    Some(te_generic("Result", vec![te("Config", 4), te("Str", 5)], 6)),
                    None,
                    vec!["Net"],
                    vec![
                        Stmt::Let {
                            name: "cfg".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::StructLit {
                                    name: "Config".into(),
                                    type_args: vec![],
                                    fields: vec![(
                                        "port".into(),
                                        call(ident("Int32", 7), vec![e(ExprKind::Int(8080), 8)], 9),
                                    )],
                                },
                                10,
                            ),
                            span: sp(11),
                        },
                        Stmt::Let {
                            name: "_raw_json".into(),
                            mutable: false,
                            ty: Some(te("Str", 12)),
                            value: call(
                                field(ident("Json", 13), "encode", 14),
                                vec![ident("cfg", 15)],
                                16,
                            ),
                            span: sp(17),
                        },
                        Stmt::Let {
                            name: "_resp".into(),
                            mutable: false,
                            ty: Some(te_generic("Result", vec![te("Str", 18), te("Str", 19)], 20)),
                            value: call(
                                field(ident("Net", 21), "http_get", 22),
                                vec![e(ExprKind::Str("https://example.com".into()), 23)],
                                24,
                            ),
                            span: sp(25),
                        },
                        Stmt::Return {
                            value: Some(call_generic(
                                field(ident("Json", 26), "decode", 27),
                                vec![te("Config", 28)],
                                vec![e(ExprKind::Str("{\"port\":8080}".into()), 29)],
                                30,
                            )),
                            span: sp(31),
                        },
                    ],
                    3,
                ),
                // Pure function calling Net.http_post without uses (Net) -> E0401,
                // plus with Net.mock(...) -> OK!
                simple_fn(
                    "pure_net_check",
                    vec![],
                    None,
                    None,
                    vec![],
                    vec![
                        Stmt::Expr(call(
                            field(ident("Net", 40), "http_post", 41),
                            vec![
                                e(ExprKind::Str("u".into()), 42),
                                e(ExprKind::Str("b".into()), 43),
                            ],
                            44,
                        )),
                        Stmt::Expr(e(
                            ExprKind::With {
                                overrides: vec![CapOverride {
                                    cap: "Net".into(),
                                    method: "mock".into(),
                                    args: vec![
                                        e(ExprKind::Str("u".into()), 45),
                                        e(ExprKind::Str("ok".into()), 46),
                                    ],
                                    span: sp(47),
                                }],
                                body: Block {
                                    stmts: vec![Stmt::Expr(call(
                                        field(ident("Net", 48), "http_get", 49),
                                        vec![e(ExprKind::Str("u".into()), 50)],
                                        51,
                                    ))],
                                    span: sp(52),
                                },
                            },
                            53,
                        )),
                    ],
                    39,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert_eq!(diags.items.len(), 1, "expected 1 E0401 error, got {:?}", diags.items);
        assert!(has_code(&diags, "E0401"));
        assert!(checked.json_types.contains(&Type::Struct("Config".into())));
        assert!(checked.needs_tls);
        assert!(!checked.needs_sqlite);
        assert!(!checked.needs_pthread);
    }

    #[test]
    fn test_v02_structured_concurrency_scope_and_spawn_e0404_e0405() {
        let prog = Program {
            items: vec![
                // Valid scope/spawn/join
                simple_fn(
                    "concurrent_ok",
                    vec![],
                    Some(te("Int", 2)),
                    None,
                    vec!["Io"],
                    vec![Stmt::Return {
                        value: Some(e(
                            ExprKind::Scope {
                                body: Block {
                                    stmts: vec![
                                        Stmt::Let {
                                            name: "t".into(),
                                            mutable: false,
                                            ty: Some(te_generic("Task", vec![te("Int", 3)], 4)),
                                            value: e(
                                                ExprKind::Spawn {
                                                    expr: Box::new(e(ExprKind::Int(42), 5)),
                                                },
                                                6,
                                            ),
                                            span: sp(7),
                                        },
                                        Stmt::Expr(call(
                                            field(ident("t", 8), "join", 9),
                                            vec![],
                                            10,
                                        )),
                                    ],
                                    span: sp(11),
                                },
                            },
                            12,
                        )),
                        span: sp(13),
                    }],
                    1,
                ),
                // spawn outside scope -> E0404, returning Task from scope -> E0405
                simple_fn(
                    "concurrent_bad",
                    vec![],
                    None,
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "_bad_outside".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::Spawn {
                                    expr: Box::new(e(ExprKind::Int(1), 20)),
                                },
                                21,
                            ),
                            span: sp(22),
                        },
                        Stmt::Let {
                            name: "_escaped".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::Scope {
                                    body: Block {
                                        stmts: vec![Stmt::Expr(e(
                                            ExprKind::Spawn {
                                                expr: Box::new(e(ExprKind::Int(2), 23)),
                                            },
                                            24,
                                        ))],
                                        span: sp(25),
                                    },
                                },
                                26,
                            ),
                            span: sp(27),
                        },
                    ],
                    19,
                ),
                // Function returning Task[Int] -> E0405
                simple_fn(
                    "bad_ret_task",
                    vec![],
                    Some(te_generic("Task", vec![te("Int", 30)], 31)),
                    None,
                    vec![],
                    vec![Stmt::Return {
                        value: Some(e(
                            ExprKind::Scope {
                                body: Block {
                                    stmts: vec![Stmt::Expr(e(
                                        ExprKind::Spawn {
                                            expr: Box::new(e(ExprKind::Int(3), 32)),
                                        },
                                        33,
                                    ))],
                                    span: sp(34),
                                },
                            },
                            35,
                        )),
                        span: sp(36),
                    }],
                    29,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert!(has_code(&diags, "E0404"));
        assert!(diags.items.iter().filter(|d| d.code == "E0405").count() >= 3);
        assert!(checked.needs_pthread);
    }

    #[test]
    fn test_v02_generic_impl_and_enum_and_task_outer_assign() {
        let prog = Program {
            items: vec![
                Item::Struct(StructDecl {
                    is_pub: false,
                    name: "Box".into(),
                    type_params: vec![TypeParam {
                        name: "T".into(),
                        bound: None,
                        span: sp(1),
                    }],
                    fields: vec![Field {
                        name: "val".into(),
                        ty: te("T", 2),
                        span: sp(2),
                    }],
                    span: sp(3),
                }),
                Item::Impl(ImplDecl {
                    type_params: vec![TypeParam {
                        name: "T".into(),
                        bound: None,
                        span: sp(4),
                    }],
                    trait_name: None,
                    target: te_generic("Box", vec![te("T", 5)], 6),
                    methods: vec![
                        FnDecl {
                            is_pub: false,
                            name: "new".into(),
                            type_params: vec![],
                            params: vec![param("val", false, te("T", 7), 8)],
                            ret_type: Some(te_generic("Box", vec![te("T", 9)], 10)),
                            err_type: None,
                            uses: vec![],
                            requires: vec![],
                            ensures: vec![],
                            body: Block {
                                stmts: vec![Stmt::Return {
                                    value: Some(e(
                                        ExprKind::StructLit {
                                            name: "Box".into(),
                                            type_args: vec![],
                                            fields: vec![("val".into(), ident("val", 11))],
                                        },
                                        12,
                                    )),
                                    span: sp(13),
                                }],
                                span: sp(14),
                            },
                            span: sp(15),
                        },
                        FnDecl {
                            is_pub: false,
                            name: "get".into(),
                            type_params: vec![],
                            params: vec![self_param(false, 16)],
                            ret_type: Some(te("T", 17)),
                            err_type: None,
                            uses: vec![],
                            requires: vec![],
                            ensures: vec![],
                            body: Block {
                                stmts: vec![Stmt::Return {
                                    value: Some(field(ident("self", 18), "val", 19)),
                                    span: sp(20),
                                }],
                                span: sp(21),
                            },
                            span: sp(22),
                        },
                    ],
                    span: sp(23),
                }),
                Item::Enum(EnumDecl {
                    is_pub: false,
                    name: "MyOpt".into(),
                    type_params: vec![TypeParam {
                        name: "T".into(),
                        bound: None,
                        span: sp(24),
                    }],
                    variants: vec![
                        Variant {
                            name: "Some".into(),
                            fields: vec![Field {
                                name: "v".into(),
                                ty: te("T", 25),
                                span: sp(25),
                            }],
                            span: sp(26),
                        },
                        Variant {
                            name: "None".into(),
                            fields: vec![],
                            span: sp(27),
                        },
                    ],
                    span: sp(28),
                }),
                simple_fn(
                    "generic_impl_and_enum",
                    vec![],
                    Some(te("Int", 29)),
                    None,
                    vec!["Net"],
                    vec![
                        Stmt::Let {
                            name: "b".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                field(ident("Box", 30), "new", 31),
                                vec![e(ExprKind::Int(42), 32)],
                                33,
                            ),
                            span: sp(34),
                        },
                        Stmt::Let {
                            name: "v".into(),
                            mutable: false,
                            ty: Some(te("Int", 35)),
                            value: call(field(ident("b", 36), "get", 37), vec![], 38),
                            span: sp(39),
                        },
                        Stmt::Let {
                            name: "mo".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                field(ident("MyOpt", 40), "Some", 41),
                                vec![ident("v", 42)],
                                43,
                            ),
                            span: sp(44),
                        },
                        Stmt::Let {
                            name: "out".into(),
                            mutable: false,
                            ty: Some(te("Int", 45)),
                            value: e(
                                ExprKind::Match {
                                    scrutinee: Box::new(ident("mo", 46)),
                                    arms: vec![
                                        MatchArm {
                                            pattern: Pattern::Variant {
                                                enum_name: Some("MyOpt".into()),
                                                variant_name: "Some".into(),
                                                bindings: vec![Pattern::Ident("x".into(), sp(47))],
                                                span: sp(48),
                                            },
                                            body: ident("x", 49),
                                            span: sp(50),
                                        },
                                        MatchArm {
                                            pattern: Pattern::Variant {
                                                enum_name: Some("MyOpt".into()),
                                                variant_name: "None".into(),
                                                bindings: vec![],
                                                span: sp(51),
                                            },
                                            body: e(ExprKind::Int(0), 52),
                                            span: sp(53),
                                        },
                                    ],
                                },
                                54,
                            ),
                            span: sp(55),
                        },
                        // Valid spawn using Net inside scope
                        Stmt::Expr(e(
                            ExprKind::Scope {
                                body: Block {
                                    stmts: vec![
                                        Stmt::Let {
                                            name: "t".into(),
                                            mutable: false,
                                            ty: None,
                                            value: e(
                                                ExprKind::Spawn {
                                                    expr: Box::new(call(
                                                        field(ident("Net", 56), "http_get", 57),
                                                        vec![e(ExprKind::Str("https://a".into()), 58)],
                                                        59,
                                                    )),
                                                },
                                                60,
                                            ),
                                            span: sp(61),
                                        },
                                        Stmt::Let {
                                            name: "_r".into(),
                                            mutable: false,
                                            ty: Some(te_generic("Result", vec![te("Str", 62), te("Str", 63)], 64)),
                                            value: call(field(ident("t", 65), "join", 66), vec![], 67),
                                            span: sp(68),
                                        },
                                    ],
                                    span: sp(69),
                                },
                            },
                            70,
                        )),
                        Stmt::Return {
                            value: Some(ident("out", 71)),
                            span: sp(72),
                        },
                    ],
                    73,
                ),
                // Assigning Task to outer variable -> E0405, Json.decode missing type_arg -> E0204
                simple_fn(
                    "outer_assign_and_json_err",
                    vec![],
                    None,
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "outer_t".into(),
                            mutable: true,
                            ty: Some(te_generic("Option", vec![te_generic("Task", vec![te("Int", 80)], 81)], 82)),
                            value: field(ident("Option", 83), "None", 84),
                            span: sp(85),
                        },
                        Stmt::Expr(e(
                            ExprKind::Scope {
                                body: Block {
                                    stmts: vec![Stmt::Assign {
                                        target: ident("outer_t", 86),
                                        value: call(
                                            ident("Some", 87),
                                            vec![e(
                                                ExprKind::Spawn {
                                                    expr: Box::new(e(ExprKind::Int(1), 88)),
                                                },
                                                89,
                                            )],
                                            90,
                                        ),
                                        span: sp(91),
                                    }],
                                    span: sp(92),
                                },
                            },
                            93,
                        )),
                        Stmt::Let {
                            name: "_bad_decode".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                field(ident("Json", 94), "decode", 95),
                                vec![e(ExprKind::Str("{}".into()), 96)],
                                97,
                            ),
                            span: sp(98),
                        },
                    ],
                    99,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert!(has_code(&diags, "E0405"));
        assert!(has_code(&diags, "E0204"));
        assert_eq!(diags.items.len(), 2, "expected E0405 and E0204, got {:?}", diags.items);
        assert_eq!(
            checked.generic_calls.get(&Checker::span_key(sp(33))),
            Some(&vec![Type::Int])
        );
        assert_eq!(
            checked.method_targets.get(&Checker::span_key(sp(33))),
            Some(&("Box".to_string(), "new".to_string()))
        );
        assert_eq!(
            checked.method_targets.get(&Checker::span_key(sp(38))),
            Some(&("Box".to_string(), "get".to_string()))
        );
    }

    #[test]
    fn test_v03_closures_inference_captures_and_calls() {
        let prog = Program {
            items: vec![
                // Struct holding a function field
                Item::Struct(StructDecl {
                    is_pub: false,
                    name: "Handler".into(),
                    type_params: vec![],
                    fields: vec![Field {
                        name: "cb".into(),
                        ty: TypeExpr::Fn {
                            params: vec![te("Int", 1)],
                            ret: Box::new(te("Int", 2)),
                            span: sp(3),
                        },
                        span: sp(4),
                    }],
                    span: sp(5),
                }),
                // Valid closures: zero-arg, explicit, inferred, capture immutable, nested capture, direct call
                simple_fn(
                    "closures_ok",
                    vec![],
                    Some(te("Int", 10)),
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "factor".into(),
                            mutable: false,
                            ty: None,
                            value: e(ExprKind::Int(10), 11),
                            span: sp(12),
                        },
                        Stmt::Let {
                            name: "zero".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::Closure {
                                    params: vec![],
                                    ret_type: None,
                                    body: Box::new(e(ExprKind::Int(42), 13)),
                                },
                                14,
                            ),
                            span: sp(15),
                        },
                        Stmt::Let {
                            name: "add".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::Closure {
                                    params: vec![
                                        ClosureParam {
                                            name: "a".into(),
                                            ty: Some(te("Int", 16)),
                                            span: sp(17),
                                        },
                                        ClosureParam {
                                            name: "b".into(),
                                            ty: Some(te("Int", 18)),
                                            span: sp(19),
                                        },
                                    ],
                                    ret_type: Some(te("Int", 20)),
                                    body: Box::new(e(
                                        ExprKind::Block(Block {
                                            stmts: vec![Stmt::Return {
                                                value: Some(bin(
                                                    BinOp::Add,
                                                    ident("a", 21),
                                                    ident("b", 22),
                                                    23,
                                                )),
                                                span: sp(24),
                                            }],
                                            span: sp(25),
                                        }),
                                        26,
                                    )),
                                },
                                27,
                            ),
                            span: sp(28),
                        },
                        Stmt::Let {
                            name: "scaled".into(),
                            mutable: false,
                            ty: Some(TypeExpr::Fn {
                                params: vec![te("Int", 29)],
                                ret: Box::new(te("Int", 30)),
                                span: sp(31),
                            }),
                            value: e(
                                ExprKind::Closure {
                                    params: vec![ClosureParam {
                                        name: "x".into(),
                                        ty: None,
                                        span: sp(32),
                                    }],
                                    ret_type: None,
                                    body: Box::new(bin(
                                        BinOp::Mul,
                                        ident("x", 33),
                                        ident("factor", 34),
                                        35,
                                    )),
                                },
                                36,
                            ),
                            span: sp(37),
                        },
                        Stmt::Let {
                            name: "h".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::StructLit {
                                    name: "Handler".into(),
                                    type_args: vec![],
                                    fields: vec![("cb".into(), ident("scaled", 38))],
                                },
                                39,
                            ),
                            span: sp(40),
                        },
                        Stmt::Return {
                            value: Some(bin(
                                BinOp::Add,
                                call(ident("zero", 41), vec![], 42),
                                bin(
                                    BinOp::Add,
                                    call(
                                        ident("add", 43),
                                        vec![e(ExprKind::Int(1), 44), e(ExprKind::Int(2), 45)],
                                        46,
                                    ),
                                    call(
                                        field(ident("h", 47), "cb", 48),
                                        vec![e(ExprKind::Int(3), 49)],
                                        50,
                                    ),
                                    51,
                                ),
                                52,
                            )),
                            span: sp(53),
                        },
                    ],
                    54,
                ),
                // Mut capture rejected (E0204), uninferred closure param rejected (E0204)
                simple_fn(
                    "closures_bad",
                    vec![],
                    None,
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "count".into(),
                            mutable: true,
                            ty: None,
                            value: e(ExprKind::Int(0), 60),
                            span: sp(61),
                        },
                        Stmt::Let {
                            name: "_bad_mut".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::Closure {
                                    params: vec![],
                                    ret_type: None,
                                    body: Box::new(ident("count", 62)),
                                },
                                63,
                            ),
                            span: sp(64),
                        },
                        Stmt::Let {
                            name: "_bad_infer".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::Closure {
                                    params: vec![ClosureParam {
                                        name: "z".into(),
                                        ty: None,
                                        span: sp(65),
                                    }],
                                    ret_type: None,
                                    body: Box::new(ident("z", 66)),
                                },
                                67,
                            ),
                            span: sp(68),
                        },
                    ],
                    69,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert_eq!(diags.items.len(), 2, "expected 2 E0204 errors, got {:?}", diags.items);
        assert!(diags.items.iter().all(|d| d.code == "E0204"));
        assert!(diags
            .items
            .iter()
            .any(|d| d.message.contains("closures capture values immutably")));
        // `factor` captured by `scaled` closure at sp(36)
        assert_eq!(
            checked.closure_captures.get(&Checker::span_key(sp(36))),
            Some(&vec![("factor".to_string(), Type::Int)])
        );
        // `zero` at sp(14) has no captures
        assert_eq!(
            checked.closure_captures.get(&Checker::span_key(sp(14))),
            Some(&vec![])
        );
    }

    #[test]
    fn test_v03_list_higher_order_map_filter_any_all_each() {
        let prog = Program {
            items: vec![
                simple_fn(
                    "list_ho_ok",
                    vec![],
                    Some(te("Bool", 1)),
                    None,
                    vec!["Io"],
                    vec![
                        Stmt::Let {
                            name: "nums".into(),
                            mutable: false,
                            ty: None,
                            value: e(
                                ExprKind::List(vec![
                                    e(ExprKind::Int(1), 2),
                                    e(ExprKind::Int(2), 3),
                                    e(ExprKind::Int(3), 4),
                                ]),
                                5,
                            ),
                            span: sp(6),
                        },
                        // nums.map(|x| Int.to_str(x)) -> List[Str]
                        Stmt::Let {
                            name: "strs".into(),
                            mutable: false,
                            ty: Some(te_generic("List", vec![te("Str", 7)], 8)),
                            value: call(
                                field(ident("nums", 9), "map", 10),
                                vec![e(
                                    ExprKind::Closure {
                                        params: vec![ClosureParam {
                                            name: "x".into(),
                                            ty: None,
                                            span: sp(11),
                                        }],
                                        ret_type: None,
                                        body: Box::new(call(
                                            field(ident("Int", 12), "to_str", 13),
                                            vec![ident("x", 14)],
                                            15,
                                        )),
                                    },
                                    16,
                                )],
                                17,
                            ),
                            span: sp(18),
                        },
                        // nums.map(|x| { return x * 2 }) -> List[Int] without type annotation
                        Stmt::Let {
                            name: "doubled".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                field(ident("nums", 19), "map", 20),
                                vec![e(
                                    ExprKind::Closure {
                                        params: vec![ClosureParam {
                                            name: "x".into(),
                                            ty: None,
                                            span: sp(21),
                                        }],
                                        ret_type: None,
                                        body: Box::new(e(
                                            ExprKind::Block(Block {
                                                stmts: vec![Stmt::Return {
                                                    value: Some(bin(
                                                        BinOp::Mul,
                                                        ident("x", 22),
                                                        e(ExprKind::Int(2), 23),
                                                        24,
                                                    )),
                                                    span: sp(25),
                                                }],
                                                span: sp(26),
                                            }),
                                            27,
                                        )),
                                    },
                                    28,
                                )],
                                29,
                            ),
                            span: sp(30),
                        },
                        // doubled.filter(|x| x > 2) -> List[Int]
                        Stmt::Let {
                            name: "big".into(),
                            mutable: false,
                            ty: Some(te_generic("List", vec![te("Int", 31)], 32)),
                            value: call(
                                field(ident("doubled", 33), "filter", 34),
                                vec![e(
                                    ExprKind::Closure {
                                        params: vec![ClosureParam {
                                            name: "x".into(),
                                            ty: None,
                                            span: sp(35),
                                        }],
                                        ret_type: None,
                                        body: Box::new(bin(
                                            BinOp::Gt,
                                            ident("x", 36),
                                            e(ExprKind::Int(2), 37),
                                            38,
                                        )),
                                    },
                                    39,
                                )],
                                40,
                            ),
                            span: sp(41),
                        },
                        // strs.each(|s| Io.println(s)) -> Unit
                        Stmt::Expr(call(
                            field(ident("strs", 42), "each", 43),
                            vec![e(
                                ExprKind::Closure {
                                    params: vec![ClosureParam {
                                        name: "s".into(),
                                        ty: None,
                                        span: sp(44),
                                    }],
                                    ret_type: None,
                                    body: Box::new(call(
                                        field(ident("Io", 45), "println", 46),
                                        vec![ident("s", 47)],
                                        48,
                                    )),
                                },
                                49,
                            )],
                            50,
                        )),
                        // big.any(|x| x == 4) and big.all(|x| x > 0)
                        Stmt::Let {
                            name: "has4".into(),
                            mutable: false,
                            ty: Some(te("Bool", 51)),
                            value: call(
                                field(ident("big", 52), "any", 53),
                                vec![e(
                                    ExprKind::Closure {
                                        params: vec![ClosureParam {
                                            name: "x".into(),
                                            ty: None,
                                            span: sp(54),
                                        }],
                                        ret_type: None,
                                        body: Box::new(bin(
                                            BinOp::Eq,
                                            ident("x", 55),
                                            e(ExprKind::Int(4), 56),
                                            57,
                                        )),
                                    },
                                    58,
                                )],
                                59,
                            ),
                            span: sp(60),
                        },
                        Stmt::Return {
                            value: Some(bin(
                                BinOp::And,
                                ident("has4", 61),
                                call(
                                    field(ident("big", 62), "all", 63),
                                    vec![e(
                                        ExprKind::Closure {
                                            params: vec![ClosureParam {
                                                name: "x".into(),
                                                ty: None,
                                                span: sp(64),
                                            }],
                                            ret_type: None,
                                            body: Box::new(bin(
                                                BinOp::Gt,
                                                ident("x", 65),
                                                e(ExprKind::Int(0), 66),
                                                67,
                                            )),
                                        },
                                        68,
                                    )],
                                    69,
                                ),
                                70,
                            )),
                            span: sp(71),
                        },
                    ],
                    72,
                ),
                // Invalid filter return type -> E0204, impure each -> E0401
                simple_fn(
                    "list_ho_bad",
                    vec![],
                    None,
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "xs".into(),
                            mutable: false,
                            ty: None,
                            value: e(ExprKind::List(vec![e(ExprKind::Int(1), 80)]), 81),
                            span: sp(82),
                        },
                        Stmt::Let {
                            name: "_bad_f".into(),
                            mutable: false,
                            ty: None,
                            value: call(
                                field(ident("xs", 83), "filter", 84),
                                vec![e(
                                    ExprKind::Closure {
                                        params: vec![ClosureParam {
                                            name: "x".into(),
                                            ty: None,
                                            span: sp(85),
                                        }],
                                        ret_type: None,
                                        body: Box::new(ident("x", 86)),
                                    },
                                    87,
                                )],
                                88,
                            ),
                            span: sp(89),
                        },
                        Stmt::Expr(call(
                            field(ident("xs", 90), "each", 91),
                            vec![e(
                                ExprKind::Closure {
                                    params: vec![ClosureParam {
                                        name: "x".into(),
                                        ty: None,
                                        span: sp(92),
                                    }],
                                    ret_type: None,
                                    body: Box::new(call(
                                        field(ident("Io", 93), "println", 94),
                                        vec![call(
                                            field(ident("Int", 95), "to_str", 96),
                                            vec![ident("x", 97)],
                                            98,
                                        )],
                                        99,
                                    )),
                                },
                                100,
                            )],
                            101,
                        )),
                    ],
                    102,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert_eq!(
            diags.items.len(),
            2,
            "expected E0204 and E0401, got {:?}",
            diags.items
        );
        assert!(has_code(&diags, "E0204"));
        assert!(has_code(&diags, "E0401"));
        assert_eq!(
            checked.node_types.get(&Checker::span_key(sp(30))),
            Some(&Type::List(Box::new(Type::Int)))
        );
    }

    #[test]
    fn test_v03_extern_fn_and_ffi_capability() {
        let prog = Program {
            items: vec![
                Item::ExternFn(ExternFnDecl {
                    is_pub: false,
                    name: "c_abs".into(),
                    c_name: Some("labs".into()),
                    params: vec![param("x", false, te("Int", 1), 2)],
                    ret_type: Some(te("Int", 3)),
                    span: sp(4),
                }),
                Item::ExternFn(ExternFnDecl {
                    is_pub: true,
                    name: "puts".into(),
                    c_name: None,
                    params: vec![param("s", false, te("Str", 5), 6)],
                    ret_type: Some(te("Int", 7)),
                    span: sp(8),
                }),
                simple_fn(
                    "ffi_ok",
                    vec![],
                    Some(te("Int", 10)),
                    None,
                    vec!["Ffi"],
                    vec![
                        Stmt::Let {
                            name: "_rc".into(),
                            mutable: false,
                            ty: Some(te("Int", 11)),
                            value: call(
                                ident("puts", 12),
                                vec![e(ExprKind::Str("hi".into()), 13)],
                                14,
                            ),
                            span: sp(15),
                        },
                        Stmt::Return {
                            value: Some(call(
                                ident("c_abs", 16),
                                vec![e(ExprKind::Int(-5), 17)],
                                18,
                            )),
                            span: sp(19),
                        },
                    ],
                    20,
                ),
                simple_fn(
                    "ffi_missing_cap_and_bad_arg",
                    vec![],
                    None,
                    None,
                    vec![],
                    vec![Stmt::Let {
                        name: "_x".into(),
                        mutable: false,
                        ty: None,
                        value: call(
                            ident("c_abs", 21),
                            vec![e(ExprKind::Str("bad".into()), 22)],
                            23,
                        ),
                        span: sp(24),
                    }],
                    25,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert_eq!(diags.items.len(), 2, "expected E0401 and E0204, got {:?}", diags.items);
        assert!(has_code(&diags, "E0401"));
        assert!(has_code(&diags, "E0204"));
        assert_eq!(
            checked.extern_fns.get("c_abs"),
            Some(&ExternFnSig {
                name: "c_abs".into(),
                c_name: "labs".into(),
                params: vec![("x".into(), Type::Int)],
                ret: Type::Int,
            })
        );
        assert_eq!(
            checked.extern_fns.get("puts"),
            Some(&ExternFnSig {
                name: "puts".into(),
                c_name: "puts".into(),
                params: vec![("s".into(), Type::Str)],
                ret: Type::Int,
            })
        );
    }

    #[test]
    fn test_v03_http_server_structs_and_serve_n() {
        let prog = Program {
            items: vec![
                Item::TypeAlias(TypeAliasDecl {
                    is_pub: false,
                    name: "Port".into(),
                    distinct: true,
                    base: te("Int", 1),
                    refinement: Some(Refinement::Range {
                        min: 1,
                        max: 65535,
                        inclusive: true,
                        span: sp(2),
                    }),
                    span: sp(3),
                }),
                // Pure helper using Http.ok / Http.json / Http.status + HttpReq fields
                simple_fn(
                    "route",
                    vec![("req", te("HttpReq", 4), 5)],
                    Some(te("HttpRes", 6)),
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "_hdr".into(),
                            mutable: false,
                            ty: Some(te_generic("Option", vec![te("Str", 7)], 8)),
                            value: call(
                                field(field(ident("req", 9), "headers", 10), "get", 11),
                                vec![e(ExprKind::Str("Host".into()), 12)],
                                13,
                            ),
                            span: sp(14),
                        },
                        Stmt::Return {
                            value: Some(e(
                                ExprKind::If {
                                    cond: Box::new(bin(
                                        BinOp::Eq,
                                        field(ident("req", 15), "path", 16),
                                        e(ExprKind::Str("/api".into()), 17),
                                        18,
                                    )),
                                    then_block: Block {
                                        stmts: vec![Stmt::Expr(call(
                                            field(ident("Http", 19), "json", 20),
                                            vec![field(ident("req", 21), "body", 22)],
                                            23,
                                        ))],
                                        span: sp(24),
                                    },
                                    else_block: Some(Block {
                                        stmts: vec![Stmt::Expr(e(
                                            ExprKind::If {
                                                cond: Box::new(bin(
                                                    BinOp::Eq,
                                                    field(ident("req", 25), "method", 26),
                                                    e(ExprKind::Str("GET".into()), 27),
                                                    28,
                                                )),
                                                then_block: Block {
                                                    stmts: vec![Stmt::Expr(call(
                                                        field(ident("Http", 29), "ok", 30),
                                                        vec![e(ExprKind::Str("ok".into()), 31)],
                                                        32,
                                                    ))],
                                                    span: sp(33),
                                                },
                                                else_block: Some(Block {
                                                    stmts: vec![Stmt::Expr(call(
                                                        field(ident("Http", 34), "status", 35),
                                                        vec![
                                                            e(ExprKind::Int(405), 36),
                                                            e(ExprKind::Str("nope".into()), 37),
                                                        ],
                                                        38,
                                                    ))],
                                                    span: sp(39),
                                                }),
                                            },
                                            40,
                                        ))],
                                        span: sp(41),
                                    }),
                                },
                                42,
                            )),
                            span: sp(43),
                        },
                    ],
                    44,
                ),
                // Http.serve with Int port + Http.serve_n with Port(8080)
                simple_fn(
                    "serve_ok",
                    vec![],
                    Some(te_generic("Result", vec![te("Unit", 50), te("Str", 51)], 52)),
                    None,
                    vec!["Net"],
                    vec![
                        Stmt::Let {
                            name: "_r1".into(),
                            mutable: false,
                            ty: Some(te_generic("Result", vec![te("Unit", 53), te("Str", 54)], 55)),
                            value: call(
                                field(ident("Http", 56), "serve", 57),
                                vec![
                                    e(ExprKind::Int(8080), 58),
                                    e(
                                        ExprKind::Closure {
                                            params: vec![ClosureParam {
                                                name: "req".into(),
                                                ty: None,
                                                span: sp(59),
                                            }],
                                            ret_type: None,
                                            body: Box::new(call(
                                                ident("route", 60),
                                                vec![ident("req", 61)],
                                                62,
                                            )),
                                        },
                                        63,
                                    ),
                                ],
                                64,
                            ),
                            span: sp(65),
                        },
                        Stmt::Return {
                            value: Some(call(
                                field(ident("Http", 66), "serve_n", 67),
                                vec![
                                    call(
                                        ident("Port", 68),
                                        vec![e(ExprKind::Int(8080), 69)],
                                        70,
                                    ),
                                    e(ExprKind::Int(3), 71),
                                    e(
                                        ExprKind::Closure {
                                            params: vec![ClosureParam {
                                                name: "req".into(),
                                                ty: None,
                                                span: sp(72),
                                            }],
                                            ret_type: None,
                                            body: Box::new(call(
                                                field(ident("Http", 73), "ok", 74),
                                                vec![field(ident("req", 75), "path", 76)],
                                                77,
                                            )),
                                        },
                                        78,
                                    ),
                                ],
                                79,
                            )),
                            span: sp(80),
                        },
                    ],
                    81,
                ),
                // Missing uses (Net) -> E0401, bad port type -> E0204
                simple_fn(
                    "serve_bad",
                    vec![],
                    None,
                    None,
                    vec![],
                    vec![Stmt::Let {
                        name: "_bad".into(),
                        mutable: false,
                        ty: None,
                        value: call(
                            field(ident("Http", 90), "serve_n", 91),
                            vec![
                                e(ExprKind::Str("8080".into()), 92),
                                e(ExprKind::Int(1), 93),
                                e(
                                    ExprKind::Closure {
                                        params: vec![ClosureParam {
                                            name: "_req".into(),
                                            ty: None,
                                            span: sp(94),
                                        }],
                                        ret_type: None,
                                        body: Box::new(call(
                                            field(ident("Http", 95), "ok", 96),
                                            vec![e(ExprKind::Str("hi".into()), 97)],
                                            98,
                                        )),
                                    },
                                    99,
                                ),
                            ],
                            100,
                        ),
                        span: sp(101),
                    }],
                    102,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert_eq!(diags.items.len(), 2, "expected E0401 and E0204, got {:?}", diags.items);
        assert!(has_code(&diags, "E0401"));
        assert!(has_code(&diags, "E0204"));
        assert!(checked.structs.contains_key("HttpReq"));
        assert!(checked.structs.contains_key("HttpRes"));
    }

    #[test]
    fn test_v03_db_sqlite_capability_and_methods() {
        let prog = Program {
            items: vec![
                simple_fn(
                    "db_ok",
                    vec![],
                    Some(te("Unit", 1)),
                    Some(te("Str", 2)),
                    vec!["Db"],
                    vec![
                        Stmt::Let {
                            name: "conn".into(),
                            mutable: false,
                            ty: Some(te("DbConn", 3)),
                            value: e(
                                ExprKind::Try(Box::new(call(
                                    field(ident("Db", 4), "memory", 5),
                                    vec![],
                                    6,
                                ))),
                                7,
                            ),
                            span: sp(8),
                        },
                        Stmt::Let {
                            name: "_conn2".into(),
                            mutable: false,
                            ty: Some(te_generic("Result", vec![te("DbConn", 9), te("Str", 10)], 11)),
                            value: call(
                                field(ident("Db", 12), "open", 13),
                                vec![e(ExprKind::Str("app.db".into()), 14)],
                                15,
                            ),
                            span: sp(16),
                        },
                        Stmt::Let {
                            name: "_changed".into(),
                            mutable: false,
                            ty: Some(te("Int", 17)),
                            value: e(
                                ExprKind::Try(Box::new(call(
                                    field(ident("conn", 18), "exec", 19),
                                    vec![
                                        e(ExprKind::Str("INSERT INTO t VALUES (?)".into()), 20),
                                        e(ExprKind::List(vec![e(ExprKind::Str("v".into()), 21)]), 22),
                                    ],
                                    23,
                                ))),
                                24,
                            ),
                            span: sp(25),
                        },
                        Stmt::Let {
                            name: "_rows".into(),
                            mutable: false,
                            ty: Some(te_generic(
                                "List",
                                vec![te_generic("Map", vec![te("Str", 26), te("Str", 27)], 28)],
                                29,
                            )),
                            value: e(
                                ExprKind::Try(Box::new(call(
                                    field(ident("conn", 30), "query", 31),
                                    vec![
                                        e(ExprKind::Str("SELECT * FROM t".into()), 32),
                                        e(ExprKind::List(vec![]), 33),
                                    ],
                                    34,
                                ))),
                                35,
                            ),
                            span: sp(36),
                        },
                        Stmt::Expr(call(field(ident("conn", 37), "close", 38), vec![], 39)),
                    ],
                    40,
                ),
                simple_fn(
                    "db_missing_cap",
                    vec![("c", te("DbConn", 50), 51)],
                    None,
                    None,
                    vec![],
                    vec![
                        Stmt::Let {
                            name: "_r".into(),
                            mutable: false,
                            ty: None,
                            value: call(field(ident("Db", 52), "memory", 53), vec![], 54),
                            span: sp(55),
                        },
                        Stmt::Expr(call(field(ident("c", 56), "close", 57), vec![], 58)),
                    ],
                    59,
                ),
            ],
        };
        let (checked, diags) = check(&prog);
        assert_eq!(diags.items.len(), 2, "expected 2 E0401 errors, got {:?}", diags.items);
        assert!(diags.items.iter().all(|d| d.code == "E0401"));
        assert!(checked.needs_sqlite);
    }

    fn check_src(src: &str) -> (CheckedProgram, DiagnosticBag) {
        let (tokens, lex_diags) = crate::lexer::tokenize(src);
        assert!(!lex_diags.has_errors(), "lex errors: {:?}", lex_diags.items);
        let (prog, parse_diags) = crate::parser::parse(&tokens);
        assert!(!parse_diags.has_errors(), "parse errors: {:?}", parse_diags.items);
        check(&prog)
    }

    #[test]
    fn test_list_filled_set_and_float_math_parse() {
        let src = r#"
fn ok_ops() -> Result[Float, Str] {
    let mut xs = List.filled[Float](4, 1.5)
    let ok_set: Bool = xs.set(1, 2.5)
    let _b = ok_set
    let r1 = Float.sqrt(9.0)
    let r2 = Float.pow(r1, 2.0)
    let _sum = r2 + 1.0
    Float.parse("3.5")
}

fn bad_ops() {
    let mut xs = List.filled[Int](2, 0)
    xs.set("bad", 1)
    xs.set(0, "bad")
    let _p = Float.parse(123)
}
"#;
        let (_checked, diags) = check_src(src);
        assert_eq!(diags.items.len(), 3, "expected 3 E0204 errors, got {:?}", diags.items);
        assert!(diags.items.iter().all(|d| d.code == "E0204"));
    }

    #[test]
    fn test_operator_traits_add_sub_mul_div() {
        let src = r#"
trait Add {
    fn add(self, other: Self) -> Self
}
trait Sub {
    fn sub(self, other: Self) -> Self
}
trait Mul {
    fn mul(self, s: Float) -> Self
}
trait Div {
    fn div(self, s: Float) -> Self
}

struct Vec2 {
    x: Float
    y: Float
}

impl Add for Vec2 {
    fn add(self, other: Self) -> Self {
        Vec2 { x: self.x + other.x, y: self.y + other.y }
    }
}
impl Sub for Vec2 {
    fn sub(self, other: Self) -> Self {
        Vec2 { x: self.x - other.x, y: self.y - other.y }
    }
}
impl Mul for Vec2 {
    fn mul(self, s: Float) -> Self {
        Vec2 { x: self.x * s, y: self.y * s }
    }
}
impl Div for Vec2 {
    fn div(self, s: Float) -> Self {
        Vec2 { x: self.x / s, y: self.y / s }
    }
}

fn compute(a: Vec2, b: Vec2) -> Vec2 {
    let c = a + b
    let d = c - b
    let e = d * 2.0
    e / 2.0
}

fn bad_compute(a: Vec2) -> Vec2 {
    a + 1.0
}
"#;
        let (checked, diags) = check_src(src);
        assert_eq!(diags.items.len(), 1, "expected 1 E0204 error, got {:?}", diags.items);
        assert_eq!(diags.items[0].code, "E0204");
        assert!(checked.method_targets.values().any(|(t, m)| t == "Vec2" && m == "add"));
        assert!(checked.method_targets.values().any(|(t, m)| t == "Vec2" && m == "sub"));
        assert!(checked.method_targets.values().any(|(t, m)| t == "Vec2" && m == "mul"));
        assert!(checked.method_targets.values().any(|(t, m)| t == "Vec2" && m == "div"));
    }
}
