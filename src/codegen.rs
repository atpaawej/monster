use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use crate::ast::{
    BinOp, Block, CapOverride, Expr, ExprKind, FnDecl, ForIter, ImplDecl, Item, Pattern,
    RefineTarget, Refinement, Stmt, TestDecl, TypeExpr, UnaryOp,
};
use crate::span::Span;
use crate::types::{
    CheckedProgram, EnumInfo, FnSig, SelfMode, StructInfo, Type, TypeAliasInfo, VariantInfo,
};

pub fn generate_c(checked: &CheckedProgram, test_mode: bool) -> String {
    let mut cg = Codegen::new(checked, test_mode);
    cg.generate()
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum TypeKey {
    Struct(String),
    GenericStruct(String, Vec<Type>),
    Enum(String),
    GenericEnum(String, Vec<Type>),
    Error(String),
    MapEntry(Type, Type),
    SetEntry(Type),
    Option(Type),
    Result(Type, Type),
    Try(Type, Type),
    TaskCore(Type),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct MonoFnKey {
    name: String,
    args: Vec<Type>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct MonoMethodKey {
    type_name: String,
    method_name: String,
    args: Vec<Type>,
}

struct Codegen<'a> {
    checked: &'a CheckedProgram,
    test_mode: bool,
    out: String,
    spawn_buf: String,
    spawn_counter: usize,
    has_concurrency: bool,
    has_net: bool,
    has_json: bool,

    lists: BTreeMap<String, Type>,
    maps: BTreeMap<String, (Type, Type)>,
    sets: BTreeMap<String, Type>,
    options: BTreeMap<String, Type>,
    results: BTreeMap<String, (Type, Type)>,
    tries: BTreeMap<String, (Type, Type)>,
    tasks: BTreeMap<String, Type>,

    generic_structs: BTreeMap<String, (String, Vec<Type>)>,
    generic_enums: BTreeMap<String, (String, Vec<Type>)>,
    mono_fns: BTreeSet<MonoFnKey>,
    mono_methods: BTreeSet<MonoMethodKey>,
    json_types: BTreeMap<String, Type>,

    hash_types: BTreeMap<String, Type>,
    needs_drop_cache: HashMap<Type, bool>,
}

impl<'a> Codegen<'a> {
    fn new(checked: &'a CheckedProgram, test_mode: bool) -> Self {
        Self {
            checked,
            test_mode,
            out: String::with_capacity(16384),
            spawn_buf: String::new(),
            spawn_counter: 0,
            has_concurrency: false,
            has_net: false,
            has_json: !checked.json_types.is_empty(),
            lists: BTreeMap::new(),
            maps: BTreeMap::new(),
            sets: BTreeMap::new(),
            options: BTreeMap::new(),
            results: BTreeMap::new(),
            tries: BTreeMap::new(),
            tasks: BTreeMap::new(),
            generic_structs: BTreeMap::new(),
            generic_enums: BTreeMap::new(),
            mono_fns: BTreeSet::new(),
            mono_methods: BTreeSet::new(),
            json_types: BTreeMap::new(),
            hash_types: BTreeMap::new(),
            needs_drop_cache: HashMap::new(),
        }
    }

    fn next_spawn_id(&mut self) -> usize {
        let id = self.spawn_counter;
        self.spawn_counter += 1;
        id
    }

    fn generate(&mut self) -> String {
        self.collect_all_types();
        self.emit_prelude();
        self.emit_forward_type_decls();
        self.emit_enum_tags();
        self.emit_collection_struct_defs();
        self.emit_composite_type_defs();
        self.emit_retain_drop_helpers();
        self.emit_hash_eq_helpers();
        self.emit_collection_helpers();
        self.emit_refinement_parsers();
        self.emit_stdlib_helpers();
        self.emit_json_helpers();
        self.emit_fn_forward_decls();

        let fn_defs_buf = self.emit_all_fn_defs();
        self.out.push_str(&self.spawn_buf);
        self.out.push_str(&fn_defs_buf);
        self.emit_main();
        std::mem::take(&mut self.out)
    }

    fn canonical_type(&self, ty: &Type) -> Type {
        let resolved = self.checked.resolve_base_type(ty);
        match resolved {
            Type::List(inner) => Type::List(Box::new(self.canonical_type(&inner))),
            Type::Map(k, v) => Type::Map(
                Box::new(self.canonical_type(&k)),
                Box::new(self.canonical_type(&v)),
            ),
            Type::Set(inner) => Type::Set(Box::new(self.canonical_type(&inner))),
            Type::Option(inner) => Type::Option(Box::new(self.canonical_type(&inner))),
            Type::Result(ok, err) => Type::Result(
                Box::new(self.canonical_type(&ok)),
                Box::new(self.canonical_type(&err)),
            ),
            Type::Task(inner) => Type::Task(Box::new(self.canonical_type(&inner))),
            Type::GenericStruct(name, args) => Type::GenericStruct(
                name,
                args.into_iter().map(|a| self.canonical_type(&a)).collect(),
            ),
            Type::GenericEnum(name, args) => Type::GenericEnum(
                name,
                args.into_iter().map(|a| self.canonical_type(&a)).collect(),
            ),
            Type::Error(ref name)
                if name == "RefineErr" && !self.checked.errors.contains_key(name) =>
            {
                Type::Str
            }
            Type::Struct(ref name)
                if name == "RefineErr" && !self.checked.structs.contains_key(name) =>
            {
                Type::Str
            }
            Type::Unknown => Type::Unit,
            other => other,
        }
    }

    fn subst_type_with(ty: &Type, subst: &HashMap<String, Type>) -> Type {
        if subst.is_empty() {
            return ty.clone();
        }
        match ty {
            Type::TypeParam(name) => subst.get(name).cloned().unwrap_or_else(|| ty.clone()),
            Type::List(inner) => Type::List(Box::new(Self::subst_type_with(inner, subst))),
            Type::Map(k, v) => Type::Map(
                Box::new(Self::subst_type_with(k, subst)),
                Box::new(Self::subst_type_with(v, subst)),
            ),
            Type::Set(inner) => Type::Set(Box::new(Self::subst_type_with(inner, subst))),
            Type::Option(inner) => Type::Option(Box::new(Self::subst_type_with(inner, subst))),
            Type::Result(ok, err) => Type::Result(
                Box::new(Self::subst_type_with(ok, subst)),
                Box::new(Self::subst_type_with(err, subst)),
            ),
            Type::Task(inner) => Type::Task(Box::new(Self::subst_type_with(inner, subst))),
            Type::GenericStruct(name, args) => Type::GenericStruct(
                name.clone(),
                args.iter()
                    .map(|a| Self::subst_type_with(a, subst))
                    .collect(),
            ),
            Type::GenericEnum(name, args) => Type::GenericEnum(
                name.clone(),
                args.iter()
                    .map(|a| Self::subst_type_with(a, subst))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    fn type_has_type_param(ty: &Type) -> bool {
        match ty {
            Type::TypeParam(_) => true,
            Type::List(a) | Type::Set(a) | Type::Option(a) | Type::Task(a) => {
                Self::type_has_type_param(a)
            }
            Type::Map(k, v) | Type::Result(k, v) => {
                Self::type_has_type_param(k) || Self::type_has_type_param(v)
            }
            Type::GenericStruct(_, args) | Type::GenericEnum(_, args) => {
                args.iter().any(Self::type_has_type_param)
            }
            _ => false,
        }
    }

    fn c_type_id(&self, ty: &Type) -> String {
        match self.canonical_type(ty) {
            Type::Int => "int64_t".to_string(),
            Type::Int32 => "int32_t".to_string(),
            Type::Byte => "uint8_t".to_string(),
            Type::Float => "double".to_string(),
            Type::Bool => "bool".to_string(),
            Type::Str => "MnStr".to_string(),
            Type::Unit | Type::Unknown => "uint8_t".to_string(),
            Type::Struct(name) => format!("MnS_{}", sanitize_ident(&name)),
            Type::GenericStruct(name, args) => {
                let arg_ids: Vec<String> = args.iter().map(|a| self.c_type_id(a)).collect();
                format!("MnS_{}_{}", sanitize_ident(&name), arg_ids.join("_"))
            }
            Type::Enum(name) => format!("MnE_{}", sanitize_ident(&name)),
            Type::GenericEnum(name, args) => {
                let arg_ids: Vec<String> = args.iter().map(|a| self.c_type_id(a)).collect();
                format!("MnE_{}_{}", sanitize_ident(&name), arg_ids.join("_"))
            }
            Type::Error(name) => format!("MnErr_{}", sanitize_ident(&name)),
            Type::List(inner) => format!("MnList_{}", self.c_type_id(&inner)),
            Type::Map(k, v) => format!("MnMap_{}_{}", self.c_type_id(&k), self.c_type_id(&v)),
            Type::Set(inner) => format!("MnSet_{}", self.c_type_id(&inner)),
            Type::Option(inner) => format!("MnOpt_{}", self.c_type_id(&inner)),
            Type::Result(ok, err) => {
                format!("MnRes_{}_{}", self.c_type_id(&ok), self.c_type_id(&err))
            }
            Type::Task(inner) => format!("MnTask_{}", self.c_type_id(&inner)),
            Type::TypeParam(_) => "int64_t".to_string(),
            Type::Distinct(name) => {
                let base = self.checked.resolve_base_type(&Type::Distinct(name));
                self.c_type_id(&base)
            }
        }
    }

    fn c_type(&self, ty: &Type) -> String {
        self.c_type_id(ty)
    }

    fn c_try_type(&self, ret: &Type, err: &Type) -> String {
        format!("MnTry_{}_{}", self.c_type_id(ret), self.c_type_id(err))
    }

    fn json_type_id(&self, ty: &Type) -> String {
        match ty {
            Type::Int => "Int".to_string(),
            Type::Int32 => "Int32".to_string(),
            Type::Byte => "Byte".to_string(),
            Type::Float => "Float".to_string(),
            Type::Bool => "Bool".to_string(),
            Type::Str => "Str".to_string(),
            Type::Unit | Type::Unknown => "Unit".to_string(),
            Type::Distinct(name) => format!("D_{}", sanitize_ident(name)),
            Type::Struct(name) => format!("St_{}", sanitize_ident(name)),
            Type::GenericStruct(name, args) => {
                let arg_ids: Vec<String> = args.iter().map(|a| self.json_type_id(a)).collect();
                format!("GSt_{}_{}", sanitize_ident(name), arg_ids.join("_"))
            }
            Type::Enum(name) => format!("En_{}", sanitize_ident(name)),
            Type::GenericEnum(name, args) => {
                let arg_ids: Vec<String> = args.iter().map(|a| self.json_type_id(a)).collect();
                format!("GEn_{}_{}", sanitize_ident(name), arg_ids.join("_"))
            }
            Type::Error(name) => format!("Err_{}", sanitize_ident(name)),
            Type::List(inner) => format!("L_{}", self.json_type_id(inner)),
            Type::Map(k, v) => format!("M_{}_{}", self.json_type_id(k), self.json_type_id(v)),
            Type::Set(inner) => format!("S_{}", self.json_type_id(inner)),
            Type::Option(inner) => format!("O_{}", self.json_type_id(inner)),
            Type::Result(ok, err) => {
                format!("R_{}_{}", self.json_type_id(ok), self.json_type_id(err))
            }
            Type::Task(inner) => format!("T_{}", self.json_type_id(inner)),
            Type::TypeParam(n) => format!("TP_{}", sanitize_ident(n)),
        }
    }

    fn zero_init(&self, ty: &Type) -> &'static str {
        match self.canonical_type(ty) {
            Type::Int | Type::Int32 | Type::Byte | Type::Unit | Type::Unknown | Type::TypeParam(_) => {
                "0"
            }
            Type::Float => "0.0",
            Type::Bool => "false",
            Type::Str
            | Type::Struct(_)
            | Type::GenericStruct(_, _)
            | Type::Enum(_)
            | Type::GenericEnum(_, _)
            | Type::Error(_)
            | Type::List(_)
            | Type::Map(_, _)
            | Type::Set(_)
            | Type::Option(_)
            | Type::Result(_, _)
            | Type::Task(_)
            | Type::Distinct(_) => "{0}",
        }
    }

    fn struct_fields(&self, ty: &Type) -> Vec<(String, Type)> {
        match self.canonical_type(ty) {
            Type::Struct(name) => self
                .checked
                .structs
                .get(&name)
                .map(|s| s.fields.clone())
                .unwrap_or_default(),
            Type::GenericStruct(name, args) => {
                if let Some(s) = self.checked.structs.get(&name) {
                    let subst: HashMap<String, Type> = s
                        .type_params
                        .iter()
                        .zip(args.iter())
                        .map(|((tp, _), arg)| (tp.clone(), arg.clone()))
                        .collect();
                    s.fields
                        .iter()
                        .map(|(fname, fty)| (fname.clone(), Self::subst_type_with(fty, &subst)))
                        .collect()
                } else {
                    Vec::new()
                }
            }
            _ => Vec::new(),
        }
    }

    fn enum_variants(&self, ty: &Type, is_error: bool) -> Vec<VariantInfo> {
        match self.canonical_type(ty) {
            Type::Enum(name) => self
                .checked
                .enums
                .get(&name)
                .map(|e| e.variants.clone())
                .unwrap_or_default(),
            Type::Error(name) if is_error => self
                .checked
                .errors
                .get(&name)
                .map(|e| e.variants.clone())
                .unwrap_or_default(),
            Type::GenericEnum(name, args) => {
                if let Some(e) = self.checked.enums.get(&name) {
                    let subst: HashMap<String, Type> = e
                        .type_params
                        .iter()
                        .zip(args.iter())
                        .map(|((tp, _), arg)| (tp.clone(), arg.clone()))
                        .collect();
                    e.variants
                        .iter()
                        .map(|v| VariantInfo {
                            name: v.name.clone(),
                            fields: v
                                .fields
                                .iter()
                                .map(|(fn_, ft)| (fn_.clone(), Self::subst_type_with(ft, &subst)))
                                .collect(),
                        })
                        .collect()
                } else {
                    Vec::new()
                }
            }
            _ => Vec::new(),
        }
    }

    fn type_needs_drop(&mut self, ty: &Type) -> bool {
        let canon = self.canonical_type(ty);
        if let Some(&cached) = self.needs_drop_cache.get(&canon) {
            return cached;
        }
        let mut visiting = HashSet::new();
        let res = self.type_needs_drop_rec(&canon, &mut visiting);
        self.needs_drop_cache.insert(canon, res);
        res
    }

    fn type_needs_drop_rec(&self, ty: &Type, visiting: &mut HashSet<Type>) -> bool {
        let canon = self.canonical_type(ty);
        if let Some(&cached) = self.needs_drop_cache.get(&canon) {
            return cached;
        }
        if !visiting.insert(canon.clone()) {
            return false;
        }
        let res = match &canon {
            Type::Str | Type::List(_) | Type::Map(_, _) | Type::Set(_) => true,
            Type::Option(inner) => self.type_needs_drop_rec(inner, visiting),
            Type::Result(ok, err) => {
                self.type_needs_drop_rec(ok, visiting) || self.type_needs_drop_rec(err, visiting)
            }
            Type::Struct(_) | Type::GenericStruct(_, _) => self
                .struct_fields(&canon)
                .iter()
                .any(|(_, fty)| self.type_needs_drop_rec(fty, visiting)),
            Type::Enum(_) | Type::GenericEnum(_, _) => self
                .enum_variants(&canon, false)
                .iter()
                .any(|v| v.fields.iter().any(|(_, fty)| self.type_needs_drop_rec(fty, visiting))),
            Type::Error(_) => self
                .enum_variants(&canon, true)
                .iter()
                .any(|v| v.fields.iter().any(|(_, fty)| self.type_needs_drop_rec(fty, visiting))),
            _ => false,
        };
        visiting.remove(&canon);
        res
    }

    #[allow(dead_code)]
    fn type_needs_retain_drop_fn(&self, ty: &Type) -> bool {
        let canon = self.canonical_type(ty);
        matches!(
            canon,
            Type::Str
                | Type::List(_)
                | Type::Map(_, _)
                | Type::Set(_)
                | Type::Option(_)
                | Type::Result(_, _)
                | Type::Struct(_)
                | Type::GenericStruct(_, _)
                | Type::Enum(_)
                | Type::GenericEnum(_, _)
                | Type::Error(_)
        )
    }

    fn retain_expr(&mut self, ty: &Type, expr: &str) -> String {
        let canon = self.canonical_type(ty);
        if self.type_needs_drop(&canon) {
            format!("mn_retain_{}({})", self.c_type_id(&canon), expr)
        } else {
            expr.to_string()
        }
    }

    fn drop_stmt(&mut self, ty: &Type, expr: &str) -> Option<String> {
        let canon = self.canonical_type(ty);
        if self.type_needs_drop(&canon) {
            Some(format!("mn_drop_{}({});", self.c_type_id(&canon), expr))
        } else {
            None
        }
    }

    fn register_type(&mut self, ty: &Type) {
        self.register_type_rec(ty, &mut HashSet::new());
    }

    fn register_type_rec(&mut self, ty: &Type, seen: &mut HashSet<Type>) {
        let canon = self.canonical_type(ty);
        if Self::type_has_type_param(&canon) || !seen.insert(canon.clone()) {
            return;
        }
        match &canon {
            Type::List(inner) => {
                let id = self.c_type_id(inner);
                self.lists.insert(id.clone(), (**inner).clone());
                self.options.insert(id, (**inner).clone());
                self.register_type_rec(inner, seen);
            }
            Type::Map(k, v) => {
                let id = format!("{}_{}", self.c_type_id(k), self.c_type_id(v));
                self.maps.insert(id, ((**k).clone(), (**v).clone()));
                self.hash_types.insert(self.c_type_id(k), (**k).clone());
                let kid = self.c_type_id(k);
                self.lists.insert(kid.clone(), (**k).clone());
                self.options.insert(kid, (**k).clone());
                let vid = self.c_type_id(v);
                self.options.insert(vid, (**v).clone());
                self.register_type_rec(k, seen);
                self.register_type_rec(v, seen);
            }
            Type::Set(inner) => {
                let id = self.c_type_id(inner);
                self.sets.insert(id.clone(), (**inner).clone());
                self.hash_types.insert(id, (**inner).clone());
                self.register_type_rec(inner, seen);
            }
            Type::Option(inner) => {
                let id = self.c_type_id(inner);
                self.options.insert(id, (**inner).clone());
                self.register_type_rec(inner, seen);
            }
            Type::Result(ok, err) => {
                let id = format!("{}_{}", self.c_type_id(ok), self.c_type_id(err));
                self.results.insert(id, ((**ok).clone(), (**err).clone()));
                self.register_type_rec(ok, seen);
                self.register_type_rec(err, seen);
            }
            Type::Task(inner) => {
                self.has_concurrency = true;
                let id = self.c_type_id(inner);
                self.tasks.insert(id, (**inner).clone());
                self.register_type_rec(inner, seen);
            }
            Type::GenericStruct(name, args) => {
                let id = self.c_type_id(&canon);
                self.generic_structs
                    .insert(id, (name.clone(), args.clone()));
                for (_, fty) in self.struct_fields(&canon) {
                    self.register_type_rec(&fty, seen);
                }
            }
            Type::GenericEnum(name, args) => {
                let id = self.c_type_id(&canon);
                self.generic_enums.insert(id, (name.clone(), args.clone()));
                for v in self.enum_variants(&canon, false) {
                    for (_, fty) in v.fields {
                        self.register_type_rec(&fty, seen);
                    }
                }
            }
            Type::Struct(_) => {
                for (_, fty) in self.struct_fields(&canon) {
                    self.register_type_rec(&fty, seen);
                }
            }
            Type::Enum(_) => {
                for v in self.enum_variants(&canon, false) {
                    for (_, fty) in v.fields {
                        self.register_type_rec(&fty, seen);
                    }
                }
            }
            Type::Error(_) => {
                for v in self.enum_variants(&canon, true) {
                    for (_, fty) in v.fields {
                        self.register_type_rec(&fty, seen);
                    }
                }
            }
            _ => {}
        }
    }

    fn register_json_type(&mut self, ty: &Type) {
        self.register_json_type_rec(ty, &mut HashSet::new());
    }

    fn register_json_type_rec(&mut self, ty: &Type, seen: &mut HashSet<String>) {
        if Self::type_has_type_param(ty) {
            return;
        }
        let jid = self.json_type_id(ty);
        if !seen.insert(jid.clone()) {
            return;
        }
        self.has_json = true;
        self.json_types.insert(jid, ty.clone());
        self.register_type(ty);
        let res_ty = Type::Result(Box::new(self.canonical_type(ty)), Box::new(Type::Str));
        self.register_type(&res_ty);

        match ty {
            Type::Distinct(name) => {
                if let Some(info) = self.checked.type_aliases.get(name).cloned() {
                    self.register_json_type_rec(&info.base, seen);
                }
            }
            Type::List(inner) | Type::Option(inner) | Type::Set(inner) => {
                self.register_json_type_rec(inner, seen);
            }
            Type::Map(k, v) => {
                self.register_json_type_rec(k, seen);
                self.register_json_type_rec(v, seen);
            }
            Type::Struct(name) => {
                if let Some(s) = self.checked.structs.get(name).cloned() {
                    for (_, fty) in s.fields {
                        self.register_json_type_rec(&fty, seen);
                    }
                }
            }
            Type::GenericStruct(name, args) => {
                if let Some(s) = self.checked.structs.get(name).cloned() {
                    let subst: HashMap<String, Type> = s
                        .type_params
                        .iter()
                        .zip(args.iter())
                        .map(|((tp, _), a)| (tp.clone(), a.clone()))
                        .collect();
                    for (_, fty) in s.fields {
                        let sub = Self::subst_type_with(&fty, &subst);
                        self.register_json_type_rec(&sub, seen);
                    }
                }
            }
            _ => {}
        }
    }

    fn resolve_type_expr(&self, te: &TypeExpr) -> Type {
        self.resolve_type_expr_with(te, &HashMap::new())
    }

    fn resolve_type_expr_with(&self, te: &TypeExpr, subst: &HashMap<String, Type>) -> Type {
        match te {
            TypeExpr::Unit(_) => Type::Unit,
            TypeExpr::Named { name, args, .. } => {
                if let Some(t) = subst.get(name) {
                    return t.clone();
                }
                match name.as_str() {
                    "Int" => Type::Int,
                    "Int32" => Type::Int32,
                    "Byte" => Type::Byte,
                    "Float" => Type::Float,
                    "Bool" => Type::Bool,
                    "Str" => Type::Str,
                    "Unit" => Type::Unit,
                    "List" if args.len() == 1 => {
                        Type::List(Box::new(self.resolve_type_expr_with(&args[0], subst)))
                    }
                    "Map" if args.len() == 2 => Type::Map(
                        Box::new(self.resolve_type_expr_with(&args[0], subst)),
                        Box::new(self.resolve_type_expr_with(&args[1], subst)),
                    ),
                    "Set" if args.len() == 1 => {
                        Type::Set(Box::new(self.resolve_type_expr_with(&args[0], subst)))
                    }
                    "Option" if args.len() == 1 => {
                        Type::Option(Box::new(self.resolve_type_expr_with(&args[0], subst)))
                    }
                    "Result" if args.len() == 2 => Type::Result(
                        Box::new(self.resolve_type_expr_with(&args[0], subst)),
                        Box::new(self.resolve_type_expr_with(&args[1], subst)),
                    ),
                    "Task" if args.len() == 1 => {
                        Type::Task(Box::new(self.resolve_type_expr_with(&args[0], subst)))
                    }
                    other => {
                        if let Some(s) = self.checked.structs.get(other) {
                            if !s.type_params.is_empty() || !args.is_empty() {
                                let rargs = args
                                    .iter()
                                    .map(|a| self.resolve_type_expr_with(a, subst))
                                    .collect();
                                Type::GenericStruct(other.to_string(), rargs)
                            } else {
                                Type::Struct(other.to_string())
                            }
                        } else if let Some(e) = self.checked.enums.get(other) {
                            if !e.type_params.is_empty() || !args.is_empty() {
                                let rargs = args
                                    .iter()
                                    .map(|a| self.resolve_type_expr_with(a, subst))
                                    .collect();
                                Type::GenericEnum(other.to_string(), rargs)
                            } else {
                                Type::Enum(other.to_string())
                            }
                        } else if self.checked.errors.contains_key(other) {
                            Type::Error(other.to_string())
                        } else if self.checked.type_aliases.contains_key(other) {
                            Type::Distinct(other.to_string())
                        } else {
                            Type::TypeParam(other.to_string())
                        }
                    }
                }
            }
        }
    }

    fn impl_target_name(target: &TypeExpr) -> Option<String> {
        match target {
            TypeExpr::Named { name, .. } => Some(name.clone()),
            TypeExpr::Unit(_) => Some("Unit".to_string()),
        }
    }

    fn collect_all_types(&mut self) {
        // Always ensure Option[Str] and Option[Int] are registered (in prelude).
        self.options.insert(self.c_type_id(&Type::Str), Type::Str);
        self.options.insert(self.c_type_id(&Type::Int), Type::Int);

        let node_types: Vec<Type> = self.checked.node_types.values().cloned().collect();
        for ty in &node_types {
            self.register_type(ty);
        }
        let node_errors: Vec<Type> = self.checked.node_errors.values().cloned().collect();
        for ty in &node_errors {
            self.register_type(ty);
        }
        let generic_calls: Vec<Vec<Type>> = self.checked.generic_calls.values().cloned().collect();
        for args in &generic_calls {
            for ty in args {
                self.register_type(ty);
            }
        }
        let jtypes: Vec<Type> = self.checked.json_types.iter().cloned().collect();
        for ty in &jtypes {
            self.register_json_type(ty);
        }

        let fn_sigs: Vec<FnSig> = self.checked.functions.values().cloned().collect();
        for sig in &fn_sigs {
            if !sig.type_params.is_empty() {
                continue;
            }
            for (_, pty) in &sig.params {
                self.register_type(pty);
            }
            self.register_type(&sig.ret);
            if let Some(err) = &sig.err {
                self.register_type(err);
                let ret_c = self.canonical_type(&sig.ret);
                let err_c = self.canonical_type(err);
                let tid = self.c_try_type(&ret_c, &err_c);
                self.tries.insert(tid, (ret_c, err_c));
            }
        }

        let method_sigs: Vec<((String, String), FnSig)> = self
            .checked
            .methods
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        for ((tname, _), sig) in &method_sigs {
            let is_generic_owner = self
                .checked
                .structs
                .get(tname)
                .is_some_and(|s| !s.type_params.is_empty())
                || self
                    .checked
                    .enums
                    .get(tname)
                    .is_some_and(|e| !e.type_params.is_empty());
            if !sig.type_params.is_empty() || is_generic_owner {
                continue;
            }
            for (_, pty) in &sig.params {
                self.register_type(pty);
            }
            self.register_type(&sig.ret);
            if let Some(err) = &sig.err {
                self.register_type(err);
                let ret_c = self.canonical_type(&sig.ret);
                let err_c = self.canonical_type(err);
                let tid = self.c_try_type(&ret_c, &err_c);
                self.tries.insert(tid, (ret_c, err_c));
            }
        }

        let structs: Vec<StructInfo> = self.checked.structs.values().cloned().collect();
        for s in &structs {
            if !s.type_params.is_empty() {
                continue;
            }
            for (_, fty) in &s.fields {
                self.register_type(fty);
            }
        }

        let enums: Vec<EnumInfo> = self.checked.enums.values().cloned().collect();
        for e in &enums {
            if !e.type_params.is_empty() {
                continue;
            }
            for v in &e.variants {
                for (_, fty) in &v.fields {
                    self.register_type(fty);
                }
            }
        }

        let errors: Vec<EnumInfo> = self.checked.errors.values().cloned().collect();
        for e in &errors {
            for v in &e.variants {
                for (_, fty) in &v.fields {
                    self.register_type(fty);
                }
            }
        }

        let aliases: Vec<TypeAliasInfo> = self.checked.type_aliases.values().cloned().collect();
        for alias in &aliases {
            self.register_type(&alias.base);
            if alias.refinement.is_some() {
                let base_c = self.canonical_type(&alias.base);
                let rid = format!("{}_{}", self.c_type_id(&base_c), self.c_type_id(&Type::Str));
                self.results.insert(rid, (base_c, Type::Str));
            }
        }

        // Walk AST to discover feature flags, non-generic FnDecls, and seed generic instantiations
        let mut work_fns: Vec<MonoFnKey> = Vec::new();
        let mut work_methods: Vec<MonoMethodKey> = Vec::new();

        let items = self.checked.program.items.clone();
        for item in &items {
            match item {
                Item::Fn(f) => {
                    if f.type_params.is_empty() {
                        for p in &f.params {
                            let pt = self.resolve_type_expr(&p.ty);
                            self.register_type(&pt);
                        }
                        let ret_t = f
                            .ret_type
                            .as_ref()
                            .map(|t| self.resolve_type_expr(t))
                            .unwrap_or(Type::Unit);
                        self.register_type(&ret_t);
                        if let Some(et) = &f.err_type {
                            let err_t = self.resolve_type_expr(et);
                            self.register_type(&err_t);
                            let ret_c = self.canonical_type(&ret_t);
                            let err_c = self.canonical_type(&err_t);
                            let tid = self.c_try_type(&ret_c, &err_c);
                            self.tries.insert(tid, (ret_c, err_c));
                        }
                        self.scan_block_for_uses(
                            &f.body,
                            &HashMap::new(),
                            &mut work_fns,
                            &mut work_methods,
                        );
                    }
                }
                Item::Impl(imp) => {
                    let tname = Self::impl_target_name(&imp.target).unwrap_or_default();
                    for m in &imp.methods {
                        if imp.type_params.is_empty() && m.type_params.is_empty() {
                            for p in &m.params {
                                if p.name != "self" {
                                    let pt = self.resolve_type_expr(&p.ty);
                                    self.register_type(&pt);
                                }
                            }
                            let ret_t = m
                                .ret_type
                                .as_ref()
                                .map(|t| self.resolve_type_expr(t))
                                .unwrap_or(Type::Unit);
                            self.register_type(&ret_t);
                            if let Some(et) = &m.err_type {
                                let err_t = self.resolve_type_expr(et);
                                self.register_type(&err_t);
                                let ret_c = self.canonical_type(&ret_t);
                                let err_c = self.canonical_type(&err_t);
                                let tid = self.c_try_type(&ret_c, &err_c);
                                self.tries.insert(tid, (ret_c, err_c));
                            }
                            let _ = &tname;
                            self.scan_block_for_uses(
                                &m.body,
                                &HashMap::new(),
                                &mut work_fns,
                                &mut work_methods,
                            );
                        }
                    }
                }
                Item::Test(t) => {
                    self.scan_block_for_uses(
                        &t.body,
                        &HashMap::new(),
                        &mut work_fns,
                        &mut work_methods,
                    );
                }
                _ => {}
            }
        }

        // Fixed-point monomorphization worklist
        let fn_decls: HashMap<String, FnDecl> = items
            .iter()
            .filter_map(|i| {
                if let Item::Fn(f) = i {
                    Some((f.name.clone(), f.clone()))
                } else {
                    None
                }
            })
            .collect();

        let impl_methods: HashMap<(String, String), (ImplDecl, FnDecl)> = items
            .iter()
            .filter_map(|i| {
                if let Item::Impl(imp) = i {
                    let tname = Self::impl_target_name(&imp.target)?;
                    Some(
                        imp.methods
                            .iter()
                            .map(move |m| ((tname.clone(), m.name.clone()), (imp.clone(), m.clone()))),
                    )
                } else {
                    None
                }
            })
            .flatten()
            .collect();

        while !work_fns.is_empty() || !work_methods.is_empty() {
            while let Some(key) = work_fns.pop() {
                if key.args.iter().any(Self::type_has_type_param) {
                    continue;
                }
                if !self.mono_fns.insert(key.clone()) {
                    continue;
                }
                if let Some(decl) = fn_decls.get(&key.name) {
                    let subst: HashMap<String, Type> = decl
                        .type_params
                        .iter()
                        .zip(key.args.iter())
                        .map(|(tp, a)| (tp.name.clone(), a.clone()))
                        .collect();
                    for p in &decl.params {
                        let pt = self.resolve_type_expr_with(&p.ty, &subst);
                        self.register_type(&pt);
                    }
                    let ret_t = decl
                        .ret_type
                        .as_ref()
                        .map(|t| self.resolve_type_expr_with(t, &subst))
                        .unwrap_or(Type::Unit);
                    self.register_type(&ret_t);
                    if let Some(et) = &decl.err_type {
                        let err_t = self.resolve_type_expr_with(et, &subst);
                        self.register_type(&err_t);
                        let ret_c = self.canonical_type(&ret_t);
                        let err_c = self.canonical_type(&err_t);
                        let tid = self.c_try_type(&ret_c, &err_c);
                        self.tries.insert(tid, (ret_c, err_c));
                    }
                    self.scan_block_for_uses(&decl.body, &subst, &mut work_fns, &mut work_methods);
                }
            }
            while let Some(key) = work_methods.pop() {
                if key.args.iter().any(Self::type_has_type_param) {
                    continue;
                }
                if !self.mono_methods.insert(key.clone()) {
                    continue;
                }
                if let Some((imp, m)) = impl_methods.get(&(key.type_name.clone(), key.method_name.clone())) {
                    let mut tp_names: Vec<String> =
                        imp.type_params.iter().map(|tp| tp.name.clone()).collect();
                    for tp in &m.type_params {
                        if !tp_names.contains(&tp.name) {
                            tp_names.push(tp.name.clone());
                        }
                    }
                    let subst: HashMap<String, Type> = tp_names
                        .into_iter()
                        .zip(key.args.iter().cloned())
                        .collect();
                    let self_ty = self.resolve_type_expr_with(&imp.target, &subst);
                    self.register_type(&self_ty);
                    for p in &m.params {
                        if p.name != "self" {
                            let pt = self.resolve_type_expr_with(&p.ty, &subst);
                            self.register_type(&pt);
                        }
                    }
                    let ret_t = m
                        .ret_type
                        .as_ref()
                        .map(|t| self.resolve_type_expr_with(t, &subst))
                        .unwrap_or(Type::Unit);
                    self.register_type(&ret_t);
                    if let Some(et) = &m.err_type {
                        let err_t = self.resolve_type_expr_with(et, &subst);
                        self.register_type(&err_t);
                        let ret_c = self.canonical_type(&ret_t);
                        let err_c = self.canonical_type(&err_t);
                        let tid = self.c_try_type(&ret_c, &err_c);
                        self.tries.insert(tid, (ret_c, err_c));
                    }
                    self.scan_block_for_uses(&m.body, &subst, &mut work_fns, &mut work_methods);
                }
            }
        }
    }

    fn scan_block_for_uses(
        &mut self,
        block: &Block,
        subst: &HashMap<String, Type>,
        work_fns: &mut Vec<MonoFnKey>,
        work_methods: &mut Vec<MonoMethodKey>,
    ) {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let { ty, value, span, .. } => {
                    if let Some(t) = self.checked.node_types.get(&(span.start, span.end)) {
                        let sub = Self::subst_type_with(t, subst);
                        self.register_type(&sub);
                    }
                    if let Some(te) = ty {
                        let rt = self.resolve_type_expr_with(te, subst);
                        self.register_type(&rt);
                    }
                    self.scan_expr_for_uses(value, subst, work_fns, work_methods);
                }
                Stmt::Assign { target, value, .. } => {
                    self.scan_expr_for_uses(target, subst, work_fns, work_methods);
                    self.scan_expr_for_uses(value, subst, work_fns, work_methods);
                }
                Stmt::Return { value, .. } => {
                    if let Some(e) = value {
                        self.scan_expr_for_uses(e, subst, work_fns, work_methods);
                    }
                }
                Stmt::Fail { value, .. } => {
                    self.scan_expr_for_uses(value, subst, work_fns, work_methods);
                }
                Stmt::While { cond, body, .. } => {
                    self.scan_expr_for_uses(cond, subst, work_fns, work_methods);
                    self.scan_block_for_uses(body, subst, work_fns, work_methods);
                }
                Stmt::Loop { body, .. } => {
                    self.scan_block_for_uses(body, subst, work_fns, work_methods);
                }
                Stmt::For { iter, body, .. } => {
                    match iter {
                        ForIter::Range { start, end, .. } => {
                            self.scan_expr_for_uses(start, subst, work_fns, work_methods);
                            self.scan_expr_for_uses(end, subst, work_fns, work_methods);
                        }
                        ForIter::Expr(e) => {
                            self.scan_expr_for_uses(e, subst, work_fns, work_methods);
                        }
                    }
                    self.scan_block_for_uses(body, subst, work_fns, work_methods);
                }
                Stmt::Expr(e) => {
                    self.scan_expr_for_uses(e, subst, work_fns, work_methods);
                }
                Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }

    fn scan_expr_for_uses(
        &mut self,
        expr: &Expr,
        subst: &HashMap<String, Type>,
        work_fns: &mut Vec<MonoFnKey>,
        work_methods: &mut Vec<MonoMethodKey>,
    ) {
        if let Some(t) = self.checked.node_types.get(&(expr.span.start, expr.span.end)) {
            let sub = Self::subst_type_with(t, subst);
            self.register_type(&sub);
        }
        if let Some(et) = self.checked.node_errors.get(&(expr.span.start, expr.span.end)) {
            let sub = Self::subst_type_with(et, subst);
            self.register_type(&sub);
        }
        match &expr.kind {
            ExprKind::List(elems) => {
                for e in elems {
                    self.scan_expr_for_uses(e, subst, work_fns, work_methods);
                }
            }
            ExprKind::StructLit {
                name,
                type_args,
                fields,
            } => {
                let mut resolved_args: Vec<Type> = Vec::new();
                if let Some(gargs) = self
                    .checked
                    .generic_calls
                    .get(&(expr.span.start, expr.span.end))
                {
                    resolved_args = gargs
                        .iter()
                        .map(|a| Self::subst_type_with(a, subst))
                        .collect();
                } else if !type_args.is_empty() {
                    resolved_args = type_args
                        .iter()
                        .map(|te| self.resolve_type_expr_with(te, subst))
                        .collect();
                } else if let Some(Type::GenericStruct(_, gargs)) =
                    self.checked.node_types.get(&(expr.span.start, expr.span.end))
                {
                    resolved_args = gargs
                        .iter()
                        .map(|a| Self::subst_type_with(a, subst))
                        .collect();
                }
                if !resolved_args.is_empty() {
                    let gty = Type::GenericStruct(name.clone(), resolved_args);
                    self.register_type(&gty);
                }
                for (_, fe) in fields {
                    self.scan_expr_for_uses(fe, subst, work_fns, work_methods);
                }
            }
            ExprKind::Field { base, .. } => {
                self.scan_expr_for_uses(base, subst, work_fns, work_methods);
            }
            ExprKind::Index { base, index } => {
                self.scan_expr_for_uses(base, subst, work_fns, work_methods);
                self.scan_expr_for_uses(index, subst, work_fns, work_methods);
            }
            ExprKind::Call {
                callee,
                type_args,
                args,
            } => {
                let mut call_targs: Vec<Type> = self
                    .checked
                    .generic_calls
                    .get(&(expr.span.start, expr.span.end))
                    .or_else(|| {
                        self.checked
                            .generic_calls
                            .get(&(callee.span.start, callee.span.end))
                    })
                    .map(|v| v.iter().map(|a| Self::subst_type_with(a, subst)).collect())
                    .unwrap_or_default();
                if call_targs.is_empty() && !type_args.is_empty() {
                    call_targs = type_args
                        .iter()
                        .map(|te| self.resolve_type_expr_with(te, subst))
                        .collect();
                }
                for ta in &call_targs {
                    self.register_type(ta);
                }

                if let ExprKind::Ident(fname) = &callee.kind {
                    if !call_targs.is_empty() {
                        work_fns.push(MonoFnKey {
                            name: fname.clone(),
                            args: call_targs.clone(),
                        });
                    }
                }
                if let ExprKind::Field { base, name: method } = &callee.kind {
                    if let ExprKind::Ident(obj) = &base.kind {
                        if obj == "Net" && (method == "http_get" || method == "http_post") {
                            self.has_net = true;
                            self.register_type(&Type::Result(
                                Box::new(Type::Str),
                                Box::new(Type::Str),
                            ));
                        }
                        if obj == "Int32" && method == "parse" {
                            self.register_type(&Type::Result(
                                Box::new(Type::Int32),
                                Box::new(Type::Str),
                            ));
                        }
                        if obj == "Json" && method == "encode" && !args.is_empty() {
                            if let Some(arg_ty) = self
                                .checked
                                .node_types
                                .get(&(args[0].span.start, args[0].span.end))
                                .cloned()
                            {
                                let sub = Self::subst_type_with(&arg_ty, subst);
                                self.register_json_type(&sub);
                            }
                        }
                        if obj == "Json" && method == "decode" {
                            if let Some(Type::Result(ok, _)) = self
                                .checked
                                .node_types
                                .get(&(expr.span.start, expr.span.end))
                                .cloned()
                            {
                                let sub = Self::subst_type_with(&ok, subst);
                                self.register_json_type(&sub);
                            } else if let Some(ta0) = call_targs.first() {
                                self.register_json_type(ta0);
                            }
                        }
                    }

                    if let Some((tname, mname)) = self
                        .checked
                        .method_targets
                        .get(&(expr.span.start, expr.span.end))
                        .or_else(|| {
                            self.checked
                                .method_targets
                                .get(&(callee.span.start, callee.span.end))
                        })
                        .cloned()
                    {
                        let mut margs = Vec::new();
                        if let Some(base_ty) = self
                            .checked
                            .node_types
                            .get(&(base.span.start, base.span.end))
                        {
                            let sub_base = Self::subst_type_with(base_ty, subst);
                            if let Type::GenericStruct(_, ga) | Type::GenericEnum(_, ga) = sub_base {
                                margs.extend(ga);
                            }
                        }
                        if margs.is_empty() {
                            if let Some(Type::GenericStruct(_, ga) | Type::GenericEnum(_, ga)) = self
                                .checked
                                .node_types
                                .get(&(expr.span.start, expr.span.end))
                            {
                                let sub_ga: Vec<Type> =
                                    ga.iter().map(|a| Self::subst_type_with(a, subst)).collect();
                                margs.extend(sub_ga);
                            }
                        }
                        for ta in &call_targs {
                            if !margs.contains(ta) {
                                margs.push(ta.clone());
                            }
                        }
                        if !margs.is_empty() {
                            work_methods.push(MonoMethodKey {
                                type_name: tname,
                                method_name: mname,
                                args: margs,
                            });
                        }
                    }
                }

                self.scan_expr_for_uses(callee, subst, work_fns, work_methods);
                for a in args {
                    self.scan_expr_for_uses(a, subst, work_fns, work_methods);
                }
            }
            ExprKind::Unary { expr: inner, .. } | ExprKind::Try(inner) => {
                self.scan_expr_for_uses(inner, subst, work_fns, work_methods);
            }
            ExprKind::Binary { left, right, .. } => {
                self.scan_expr_for_uses(left, subst, work_fns, work_methods);
                self.scan_expr_for_uses(right, subst, work_fns, work_methods);
            }
            ExprKind::Catch {
                expr: inner,
                handler,
                ..
            } => {
                self.scan_expr_for_uses(inner, subst, work_fns, work_methods);
                self.scan_block_for_uses(handler, subst, work_fns, work_methods);
            }
            ExprKind::NullCoalesce { expr: opt, fallback } => {
                self.scan_expr_for_uses(opt, subst, work_fns, work_methods);
                self.scan_expr_for_uses(fallback, subst, work_fns, work_methods);
            }
            ExprKind::If {
                cond,
                then_block,
                else_block,
            } => {
                self.scan_expr_for_uses(cond, subst, work_fns, work_methods);
                self.scan_block_for_uses(then_block, subst, work_fns, work_methods);
                if let Some(eb) = else_block {
                    self.scan_block_for_uses(eb, subst, work_fns, work_methods);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.scan_expr_for_uses(scrutinee, subst, work_fns, work_methods);
                for arm in arms {
                    self.scan_expr_for_uses(&arm.body, subst, work_fns, work_methods);
                }
            }
            ExprKind::With { overrides, body } => {
                for ov in overrides {
                    if ov.cap == "Net" {
                        self.has_net = true;
                    }
                    for a in &ov.args {
                        self.scan_expr_for_uses(a, subst, work_fns, work_methods);
                    }
                }
                self.scan_block_for_uses(body, subst, work_fns, work_methods);
            }
            ExprKind::Scope { body } => {
                self.has_concurrency = true;
                self.scan_block_for_uses(body, subst, work_fns, work_methods);
            }
            ExprKind::Spawn { expr: inner } => {
                self.has_concurrency = true;
                self.scan_expr_for_uses(inner, subst, work_fns, work_methods);
                if let Some(Type::Task(inner_t)) = self
                    .checked
                    .node_types
                    .get(&(expr.span.start, expr.span.end))
                {
                    let sub = Self::subst_type_with(inner_t, subst);
                    self.register_type(&Type::Task(Box::new(sub)));
                } else if let Some(inner_t) = self
                    .checked
                    .node_types
                    .get(&(inner.span.start, inner.span.end))
                {
                    let sub = Self::subst_type_with(inner_t, subst);
                    self.register_type(&Type::Task(Box::new(sub)));
                }
            }
            ExprKind::Block(b) => {
                self.scan_block_for_uses(b, subst, work_fns, work_methods);
            }
            _ => {}
        }
    }

    fn emit_prelude(&mut self) {
        let test_flag = if self.test_mode { "true" } else { "false" };
        let pthread_inc = if self.has_concurrency {
            "#include <pthread.h>\n"
        } else {
            ""
        };
        let net_inc = if self.has_net {
            "#include <sys/types.h>\n#include <sys/socket.h>\n#include <netdb.h>\n#include <unistd.h>\n"
        } else {
            ""
        };

        let prelude = format!(
            r#"#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <time.h>
#include <errno.h>
#include <limits.h>
{pthread_inc}{net_inc}
static const bool _mn_test_mode = {test_flag};
static bool _mn_current_test_failed = false;

static inline void _mn_fail_runtime(const char* _msg) {{
    fprintf(stderr, "%s\n", _msg);
    if (_mn_test_mode) {{
        __atomic_store_n(&_mn_current_test_failed, true, __ATOMIC_RELAXED);
    }} else {{
        exit(1);
    }}
}}

typedef struct {{
    int64_t refs;
    char data[];
}} MnStrRc;

typedef struct {{
    MnStrRc* rc;
    const char* data;
    int64_t len;
}} MnStr;

static inline MnStr mn_str_lit(const char* _s, int64_t _len) {{
    MnStr _r;
    _r.rc = NULL;
    _r.data = _s ? _s : "";
    _r.len = _len;
    return _r;
}}

static inline MnStr _mn_str_alloc(int64_t _len, char** _out_buf) {{
    MnStrRc* _rc = (MnStrRc*)malloc(sizeof(MnStrRc) + (size_t)_len + 1);
    if (!_rc) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    _rc->refs = 1;
    _rc->data[_len] = '\0';
    if (_out_buf) *_out_buf = _rc->data;
    MnStr _r;
    _r.rc = _rc;
    _r.data = _rc->data;
    _r.len = _len;
    return _r;
}}

static inline MnStr mn_str_new_copy(const char* _s, int64_t _len) {{
    if (_len <= 0) return mn_str_lit("", 0);
    char* _buf = NULL;
    MnStr _r = _mn_str_alloc(_len, &_buf);
    if (_s) memcpy(_buf, _s, (size_t)_len);
    return _r;
}}

static inline MnStr mn_retain_MnStr(MnStr _s) {{
    if (_s.rc != NULL) {{
        __atomic_add_fetch(&_s.rc->refs, 1, __ATOMIC_RELAXED);
    }}
    return _s;
}}

static inline void mn_drop_MnStr(MnStr _s) {{
    if (_s.rc != NULL) {{
        if (__atomic_sub_fetch(&_s.rc->refs, 1, __ATOMIC_ACQ_REL) == 0) {{
            free(_s.rc);
        }}
    }}
}}

static inline bool mn_str_eq(MnStr _a, MnStr _b) {{
    if (_a.len != _b.len) return false;
    if (_a.len == 0) return true;
    return memcmp(_a.data, _b.data, (size_t)_a.len) == 0;
}}

static inline MnStr mn_str_concat(MnStr _a, MnStr _b) {{
    int64_t _total = _a.len + _b.len;
    if (_total <= 0) return mn_str_lit("", 0);
    char* _buf = NULL;
    MnStr _r = _mn_str_alloc(_total, &_buf);
    if (_a.len > 0) memcpy(_buf, _a.data, (size_t)_a.len);
    if (_b.len > 0) memcpy(_buf + _a.len, _b.data, (size_t)_b.len);
    return _r;
}}

static inline int64_t mn_str_len(MnStr _s) {{
    return _s.len;
}}

static inline bool mn_str_contains(MnStr _s, MnStr _sub) {{
    if (_sub.len == 0) return true;
    if (_sub.len > _s.len) return false;
    for (int64_t _i = 0; _i <= _s.len - _sub.len; _i++) {{
        if (memcmp(_s.data + _i, _sub.data, (size_t)_sub.len) == 0) return true;
    }}
    return false;
}}

static inline MnStr mn_str_trim(MnStr _s) {{
    int64_t _start = 0;
    int64_t _end = _s.len;
    while (_start < _end) {{
        char _c = _s.data[_start];
        if (_c == ' ' || _c == '\t' || _c == '\n' || _c == '\r') {{
            _start++;
        }} else {{
            break;
        }}
    }}
    while (_end > _start) {{
        char _c = _s.data[_end - 1];
        if (_c == ' ' || _c == '\t' || _c == '\n' || _c == '\r') {{
            _end--;
        }} else {{
            break;
        }}
    }}
    int64_t _n = _end - _start;
    if (_n == 0) return mn_str_lit("", 0);
    return mn_str_new_copy(_s.data + _start, _n);
}}

static inline MnStr mn_int_to_str(int64_t _v) {{
    char _tmp[32];
    int _n = snprintf(_tmp, sizeof(_tmp), "%lld", (long long)_v);
    return mn_str_new_copy(_tmp, (int64_t)_n);
}}

static inline MnStr mn_int32_to_str(int32_t _v) {{
    char _tmp[24];
    int _n = snprintf(_tmp, sizeof(_tmp), "%d", (int)_v);
    return mn_str_new_copy(_tmp, (int64_t)_n);
}}

static inline MnStr mn_byte_to_str(uint8_t _v) {{
    char _tmp[16];
    int _n = snprintf(_tmp, sizeof(_tmp), "%u", (unsigned)_v);
    return mn_str_new_copy(_tmp, (int64_t)_n);
}}

static inline MnStr mn_float_to_str(double _v) {{
    char _tmp[64];
    int _n = snprintf(_tmp, sizeof(_tmp), "%g", _v);
    return mn_str_new_copy(_tmp, (int64_t)_n);
}}

static inline MnStr mn_bool_to_str(bool _v) {{
    return _v ? mn_str_lit("true", 4) : mn_str_lit("false", 5);
}}

static inline bool mn_str_starts_with(MnStr _s, MnStr _prefix) {{
    if (_prefix.len > _s.len) return false;
    if (_prefix.len == 0) return true;
    return memcmp(_s.data, _prefix.data, (size_t)_prefix.len) == 0;
}}

static inline MnStr mn_str_replace(MnStr _s, MnStr _from, MnStr _to) {{
    if (_from.len <= 0 || _from.len > _s.len) return mn_retain_MnStr(_s);
    int64_t _count = 0;
    for (int64_t _i = 0; _i <= _s.len - _from.len; ) {{
        if (memcmp(_s.data + _i, _from.data, (size_t)_from.len) == 0) {{
            _count++;
            _i += _from.len;
        }} else {{
            _i++;
        }}
    }}
    if (_count == 0) return mn_retain_MnStr(_s);
    int64_t _new_len = _s.len + _count * (_to.len - _from.len);
    char* _buf = NULL;
    MnStr _r = _mn_str_alloc(_new_len, &_buf);
    int64_t _pos = 0;
    for (int64_t _i = 0; _i < _s.len; ) {{
        if (_i <= _s.len - _from.len && memcmp(_s.data + _i, _from.data, (size_t)_from.len) == 0) {{
            if (_to.len > 0) memcpy(_buf + _pos, _to.data, (size_t)_to.len);
            _pos += _to.len;
            _i += _from.len;
        }} else {{
            _buf[_pos++] = _s.data[_i++];
        }}
    }}
    return _r;
}}

typedef struct MnOpt_MnStr MnOpt_MnStr;
struct MnOpt_MnStr {{
    bool is_some;
    MnStr val;
}};

static inline MnOpt_MnStr mn_retain_MnOpt_MnStr(MnOpt_MnStr _v) {{
    if (_v.is_some) _v.val = mn_retain_MnStr(_v.val);
    return _v;
}}

static inline void mn_drop_MnOpt_MnStr(MnOpt_MnStr _v) {{
    if (_v.is_some) mn_drop_MnStr(_v.val);
}}

typedef struct MnOpt_int64_t MnOpt_int64_t;
struct MnOpt_int64_t {{
    bool is_some;
    int64_t val;
}};

static inline MnOpt_int64_t mn_retain_MnOpt_int64_t(MnOpt_int64_t _v) {{
    return _v;
}}

static inline void mn_drop_MnOpt_int64_t(MnOpt_int64_t _v) {{
    (void)_v;
}}

static inline MnOpt_int64_t mn_int_div(int64_t _a, int64_t _b) {{
    MnOpt_int64_t _r = {{0}};
    if (_b == 0) {{
        _r.is_some = false;
        return _r;
    }}
    _r.is_some = true;
    _r.val = _a / _b;
    return _r;
}}

typedef struct {{
    bool clock_fixed;
    int64_t fixed_time_ms;
    bool rand_seeded;
    uint64_t rand_state;
    int env_count;
    MnStr env_keys[32];
    MnStr env_vals[32];
    int net_mock_count;
    MnStr net_mock_urls[32];
    MnStr net_mock_resps[32];
    int argc;
    char** argv;
}} MnCtx;

static inline void _mn_ctx_retain(MnCtx* _ctx) {{
    for (int _i = 0; _i < _ctx->env_count; _i++) {{
        _ctx->env_keys[_i] = mn_retain_MnStr(_ctx->env_keys[_i]);
        _ctx->env_vals[_i] = mn_retain_MnStr(_ctx->env_vals[_i]);
    }}
    for (int _i = 0; _i < _ctx->net_mock_count; _i++) {{
        _ctx->net_mock_urls[_i] = mn_retain_MnStr(_ctx->net_mock_urls[_i]);
        _ctx->net_mock_resps[_i] = mn_retain_MnStr(_ctx->net_mock_resps[_i]);
    }}
}}

static inline void _mn_ctx_cleanup(MnCtx* _ctx) {{
    for (int _i = 0; _i < _ctx->env_count; _i++) {{
        mn_drop_MnStr(_ctx->env_keys[_i]);
        mn_drop_MnStr(_ctx->env_vals[_i]);
    }}
    _ctx->env_count = 0;
    for (int _i = 0; _i < _ctx->net_mock_count; _i++) {{
        mn_drop_MnStr(_ctx->net_mock_urls[_i]);
        mn_drop_MnStr(_ctx->net_mock_resps[_i]);
    }}
    _ctx->net_mock_count = 0;
}}

static inline void _mn_ctx_restore(MnCtx* _ctx, const MnCtx* _saved) {{
    for (int _i = _saved->env_count; _i < _ctx->env_count; _i++) {{
        mn_drop_MnStr(_ctx->env_keys[_i]);
        mn_drop_MnStr(_ctx->env_vals[_i]);
    }}
    for (int _i = _saved->net_mock_count; _i < _ctx->net_mock_count; _i++) {{
        mn_drop_MnStr(_ctx->net_mock_urls[_i]);
        mn_drop_MnStr(_ctx->net_mock_resps[_i]);
    }}
    *_ctx = *_saved;
}}

static inline void _mn_ctx_set_env(MnCtx* _ctx, MnStr _k, MnStr _v) {{
    if (_ctx->env_count < 32) {{
        _ctx->env_keys[_ctx->env_count] = mn_retain_MnStr(_k);
        _ctx->env_vals[_ctx->env_count] = mn_retain_MnStr(_v);
        _ctx->env_count++;
    }}
}}

static inline void _mn_ctx_set_net_mock(MnCtx* _ctx, MnStr _url, MnStr _resp) {{
    if (_ctx->net_mock_count < 32) {{
        _ctx->net_mock_urls[_ctx->net_mock_count] = mn_retain_MnStr(_url);
        _ctx->net_mock_resps[_ctx->net_mock_count] = mn_retain_MnStr(_resp);
        _ctx->net_mock_count++;
    }}
}}

static inline bool mn_fs_exists(MnCtx* _ctx, MnStr _path) {{
    (void)_ctx;
    char* _pbuf = (char*)malloc((size_t)_path.len + 1);
    if (!_pbuf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    if (_path.len > 0) memcpy(_pbuf, _path.data, (size_t)_path.len);
    _pbuf[_path.len] = '\0';
    FILE* _f = fopen(_pbuf, "rb");
    free(_pbuf);
    if (_f) {{
        fclose(_f);
        return true;
    }}
    return false;
}}

static inline uint8_t mn_io_println(MnCtx* _ctx, MnStr _s) {{
    (void)_ctx;
    if (_s.len > 0 && _s.data != NULL) {{
        fwrite(_s.data, 1, (size_t)_s.len, stdout);
    }}
    fputc('\n', stdout);
    return 0;
}}

static inline uint8_t mn_io_print(MnCtx* _ctx, MnStr _s) {{
    (void)_ctx;
    if (_s.len > 0 && _s.data != NULL) {{
        fwrite(_s.data, 1, (size_t)_s.len, stdout);
    }}
    return 0;
}}

static inline uint8_t mn_io_eprintln(MnCtx* _ctx, MnStr _s) {{
    (void)_ctx;
    if (_s.len > 0 && _s.data != NULL) {{
        fwrite(_s.data, 1, (size_t)_s.len, stderr);
    }}
    fputc('\n', stderr);
    return 0;
}}

static inline int64_t mn_clock_now_ms(MnCtx* _ctx) {{
    if (_ctx != NULL && _ctx->clock_fixed) {{
        return _ctx->fixed_time_ms;
    }}
    struct timespec _ts;
    clock_gettime(CLOCK_REALTIME, &_ts);
    return (int64_t)_ts.tv_sec * 1000LL + (int64_t)(_ts.tv_nsec / 1000000LL);
}}

static inline int64_t mn_rand_int(MnCtx* _ctx, int64_t _lo, int64_t _hi) {{
    if (!_ctx->rand_seeded) {{
        struct timespec _ts;
        clock_gettime(CLOCK_REALTIME, &_ts);
        _ctx->rand_state = ((uint64_t)_ts.tv_sec * 1000000007ULL) ^ (uint64_t)_ts.tv_nsec ^ 0x9e3779b97f4a7c15ULL;
        _ctx->rand_seeded = true;
    }}
    if (_ctx->rand_state == 0) {{
        _ctx->rand_state = 0x9e3779b97f4a7c15ULL;
    }}
    uint64_t _x = _ctx->rand_state;
    _x ^= _x << 13;
    _x ^= _x >> 7;
    _x ^= _x << 17;
    _ctx->rand_state = _x;
    if (_hi <= _lo) return _lo;
    uint64_t _span = (uint64_t)_hi - (uint64_t)_lo + 1ULL;
    if (_span == 0) return _lo + (int64_t)_x;
    return _lo + (int64_t)(_x % _span);
}}

static inline MnOpt_MnStr mn_env_get(MnCtx* _ctx, MnStr _key) {{
    MnOpt_MnStr _r = {{0}};
    if (_ctx != NULL) {{
        for (int _i = _ctx->env_count - 1; _i >= 0; _i--) {{
            if (mn_str_eq(_ctx->env_keys[_i], _key)) {{
                _r.is_some = true;
                _r.val = mn_retain_MnStr(_ctx->env_vals[_i]);
                return _r;
            }}
        }}
    }}
    char* _kbuf = (char*)malloc((size_t)_key.len + 1);
    if (!_kbuf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    if (_key.len > 0) memcpy(_kbuf, _key.data, (size_t)_key.len);
    _kbuf[_key.len] = '\0';
    const char* _val = getenv(_kbuf);
    free(_kbuf);
    if (_val == NULL) {{
        _r.is_some = false;
        return _r;
    }}
    size_t _vlen = strlen(_val);
    _r.is_some = true;
    _r.val = mn_str_new_copy(_val, (int64_t)_vlen);
    return _r;
}}

"#
        );
        self.out.push_str(&prelude);

        if self.has_concurrency {
            self.out.push_str(
                r#"typedef struct {
    void* ptr;
    void (*cleanup)(void*);
} _MnScopeItem;

typedef struct {
    _MnScopeItem* items;
    int64_t len;
    int64_t cap;
} MnScope;

static inline void _mn_scope_push(MnScope* _sc, void* _ptr, void (*_cleanup)(void*)) {
    if (_sc->len >= _sc->cap) {
        int64_t _ncap = (_sc->cap == 0) ? 8 : (_sc->cap * 2);
        _MnScopeItem* _nitems = (_MnScopeItem*)realloc(_sc->items, (size_t)_ncap * sizeof(_MnScopeItem));
        if (!_nitems) { fprintf(stderr, "out of memory\n"); exit(1); }
        _sc->items = _nitems;
        _sc->cap = _ncap;
    }
    _sc->items[_sc->len].ptr = _ptr;
    _sc->items[_sc->len].cleanup = _cleanup;
    _sc->len++;
}

static inline void _mn_scope_cleanup(MnScope* _sc) {
    for (int64_t _i = _sc->len - 1; _i >= 0; _i--) {
        if (_sc->items[_i].cleanup) {
            _sc->items[_i].cleanup(_sc->items[_i].ptr);
        }
    }
    free(_sc->items);
    _sc->items = NULL;
    _sc->len = 0;
    _sc->cap = 0;
}

"#,
            );
        }
    }

    fn emit_forward_type_decls(&mut self) {
        let mut names: BTreeSet<String> = BTreeSet::new();

        for (name, info) in &self.checked.structs {
            if info.type_params.is_empty() {
                names.insert(format!("MnS_{}", sanitize_ident(name)));
            }
        }
        for id in self.generic_structs.keys() {
            names.insert(id.clone());
        }
        for (name, info) in &self.checked.enums {
            if info.type_params.is_empty() {
                names.insert(format!("MnE_{}", sanitize_ident(name)));
            }
        }
        for id in self.generic_enums.keys() {
            names.insert(id.clone());
        }
        for name in self.checked.errors.keys() {
            names.insert(format!("MnErr_{}", sanitize_ident(name)));
        }
        for inner in self.lists.values() {
            names.insert(format!("MnList_{}", self.c_type_id(inner)));
        }
        for (k, v) in self.maps.values() {
            let kid = self.c_type_id(k);
            let vid = self.c_type_id(v);
            names.insert(format!("MnMapEntry_{kid}_{vid}"));
            names.insert(format!("MnMap_{kid}_{vid}"));
        }
        for inner in self.sets.values() {
            let tid = self.c_type_id(inner);
            names.insert(format!("MnSetEntry_{tid}"));
            names.insert(format!("MnSet_{tid}"));
        }
        for inner in self.options.values() {
            let c = self.canonical_type(inner);
            if c != Type::Str && c != Type::Int {
                names.insert(format!("MnOpt_{}", self.c_type_id(&c)));
            }
        }
        for (ok, err) in self.results.values() {
            names.insert(format!(
                "MnRes_{}_{}",
                self.c_type_id(ok),
                self.c_type_id(err)
            ));
        }
        for (ret, err) in self.tries.values() {
            names.insert(self.c_try_type(ret, err));
        }
        for inner in self.tasks.values() {
            let tid = self.c_type_id(inner);
            names.insert(format!("_MnTaskCore_{tid}"));
            names.insert(format!("MnTask_{tid}"));
        }

        for n in names {
            let _ = writeln!(self.out, "typedef struct {0} {0};", n);
        }
        self.out.push('\n');
    }

    fn emit_enum_tags(&mut self) {
        let enums: BTreeMap<String, EnumInfo> = self
            .checked
            .enums
            .iter()
            .filter(|(_, v)| v.type_params.is_empty())
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        for (name, info) in enums {
            self.emit_single_enum_tag(&sanitize_ident(&name), &info.variants, false);
        }

        let genums: Vec<(String, Vec<Type>)> = self.generic_enums.values().cloned().collect();
        for (name, args) in genums {
            let ty = Type::GenericEnum(name.clone(), args);
            let id = self.c_type_id(&ty);
            let tag_suffix = id.strip_prefix("MnE_").unwrap_or(&id);
            let variants = self.enum_variants(&ty, false);
            self.emit_single_enum_tag(tag_suffix, &variants, false);
        }

        let errors: BTreeMap<String, EnumInfo> = self
            .checked
            .errors
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        for (name, info) in errors {
            self.emit_single_enum_tag(&sanitize_ident(&name), &info.variants, true);
        }
    }

    fn emit_single_enum_tag(&mut self, sname: &str, variants: &[VariantInfo], is_error: bool) {
        let tag_prefix = if is_error { "MnErrTag" } else { "MnTag" };
        let _ = writeln!(self.out, "typedef enum {{");
        if variants.is_empty() {
            let _ = writeln!(self.out, "    {}_{}_Empty = 0", tag_prefix, sname);
        } else {
            for (idx, v) in variants.iter().enumerate() {
                let comma = if idx + 1 < variants.len() { "," } else { "" };
                let _ = writeln!(
                    self.out,
                    "    {}_{}_{} = {}{}",
                    tag_prefix,
                    sname,
                    sanitize_ident(&v.name),
                    idx,
                    comma
                );
            }
        }
        let _ = writeln!(self.out, "}} {}_{};\n", tag_prefix, sname);
    }

    fn emit_collection_struct_defs(&mut self) {
        let lists: Vec<Type> = self.lists.values().cloned().collect();
        for inner in lists {
            let inner_id = self.c_type_id(&inner);
            let inner_c = self.c_type(&inner);
            let _ = writeln!(
                self.out,
                "struct MnList_{inner_id} {{\n    {inner_c}* data;\n    int64_t len;\n    int64_t cap;\n}};\n"
            );
        }
        let maps: Vec<(Type, Type)> = self.maps.values().cloned().collect();
        for (k, v) in maps {
            let kid = self.c_type_id(&k);
            let vid = self.c_type_id(&v);
            let _ = writeln!(
                self.out,
                "struct MnMap_{kid}_{vid} {{\n    MnMapEntry_{kid}_{vid}* entries;\n    int64_t len;\n    int64_t used;\n    int64_t cap;\n}};\n"
            );
        }
        let sets: Vec<Type> = self.sets.values().cloned().collect();
        for inner in sets {
            let tid = self.c_type_id(&inner);
            let _ = writeln!(
                self.out,
                "struct MnSet_{tid} {{\n    MnSetEntry_{tid}* entries;\n    int64_t len;\n    int64_t used;\n    int64_t cap;\n}};\n"
            );
        }
        let tasks: Vec<Type> = self.tasks.values().cloned().collect();
        for inner in tasks {
            let tid = self.c_type_id(&inner);
            let _ = writeln!(
                self.out,
                "struct MnTask_{tid} {{\n    _MnTaskCore_{tid}* _core;\n}};\n"
            );
        }
    }

    fn emit_composite_type_defs(&mut self) {
        let mut all_keys: BTreeMap<String, TypeKey> = BTreeMap::new();
        for (name, info) in &self.checked.structs {
            if info.type_params.is_empty() {
                all_keys.insert(format!("1_S_{}", name), TypeKey::Struct(name.clone()));
            }
        }
        for (id, (name, args)) in &self.generic_structs {
            all_keys.insert(
                format!("1_GS_{}", id),
                TypeKey::GenericStruct(name.clone(), args.clone()),
            );
        }
        for (name, info) in &self.checked.enums {
            if info.type_params.is_empty() {
                all_keys.insert(format!("2_E_{}", name), TypeKey::Enum(name.clone()));
            }
        }
        for (id, (name, args)) in &self.generic_enums {
            all_keys.insert(
                format!("2_GE_{}", id),
                TypeKey::GenericEnum(name.clone(), args.clone()),
            );
        }
        for name in self.checked.errors.keys() {
            all_keys.insert(format!("3_Err_{}", name), TypeKey::Error(name.clone()));
        }
        for (id, (k, v)) in &self.maps {
            all_keys.insert(
                format!("4_ME_{}", id),
                TypeKey::MapEntry(self.canonical_type(k), self.canonical_type(v)),
            );
        }
        for (id, inner) in &self.sets {
            all_keys.insert(
                format!("4_SE_{}", id),
                TypeKey::SetEntry(self.canonical_type(inner)),
            );
        }
        for (id, inner) in &self.options {
            let c = self.canonical_type(inner);
            if c != Type::Str && c != Type::Int {
                all_keys.insert(format!("4_Opt_{}", id), TypeKey::Option(c));
            }
        }
        for (id, (ok, err)) in &self.results {
            all_keys.insert(
                format!("5_Res_{}", id),
                TypeKey::Result(self.canonical_type(ok), self.canonical_type(err)),
            );
        }
        for (id, (ret, err)) in &self.tries {
            all_keys.insert(
                format!("6_Try_{}", id),
                TypeKey::Try(self.canonical_type(ret), self.canonical_type(err)),
            );
        }
        for (id, inner) in &self.tasks {
            all_keys.insert(
                format!("7_TC_{}", id),
                TypeKey::TaskCore(self.canonical_type(inner)),
            );
        }

        let mut visited = HashSet::new();
        for key in all_keys.into_values() {
            self.emit_composite_key_dfs(&key, &mut visited);
        }
    }

    fn type_to_dep_key(&self, ty: &Type) -> Option<TypeKey> {
        match self.canonical_type(ty) {
            Type::Struct(n) => Some(TypeKey::Struct(n)),
            Type::GenericStruct(n, args) => Some(TypeKey::GenericStruct(n, args)),
            Type::Enum(n) => Some(TypeKey::Enum(n)),
            Type::GenericEnum(n, args) => Some(TypeKey::GenericEnum(n, args)),
            Type::Error(n) => Some(TypeKey::Error(n)),
            Type::Option(inner) => {
                let c = self.canonical_type(&inner);
                if c == Type::Str || c == Type::Int {
                    None
                } else {
                    Some(TypeKey::Option(c))
                }
            }
            Type::Result(ok, err) => Some(TypeKey::Result(
                self.canonical_type(&ok),
                self.canonical_type(&err),
            )),
            // List, Map, Set, Task only contain pointers at the outer struct level
            _ => None,
        }
    }

    fn emit_composite_key_dfs(&mut self, key: &TypeKey, visited: &mut HashSet<TypeKey>) {
        if !visited.insert(key.clone()) {
            return;
        }
        let mut deps: Vec<TypeKey> = Vec::new();
        match key {
            TypeKey::Struct(name) => {
                for (_, fty) in self.struct_fields(&Type::Struct(name.clone())) {
                    if let Some(dep) = self.type_to_dep_key(&fty) {
                        deps.push(dep);
                    }
                }
            }
            TypeKey::GenericStruct(name, args) => {
                for (_, fty) in self.struct_fields(&Type::GenericStruct(name.clone(), args.clone())) {
                    if let Some(dep) = self.type_to_dep_key(&fty) {
                        deps.push(dep);
                    }
                }
            }
            TypeKey::Enum(name) => {
                for v in self.enum_variants(&Type::Enum(name.clone()), false) {
                    for (_, fty) in v.fields {
                        if let Some(dep) = self.type_to_dep_key(&fty) {
                            deps.push(dep);
                        }
                    }
                }
            }
            TypeKey::GenericEnum(name, args) => {
                for v in self.enum_variants(&Type::GenericEnum(name.clone(), args.clone()), false) {
                    for (_, fty) in v.fields {
                        if let Some(dep) = self.type_to_dep_key(&fty) {
                            deps.push(dep);
                        }
                    }
                }
            }
            TypeKey::Error(name) => {
                for v in self.enum_variants(&Type::Error(name.clone()), true) {
                    for (_, fty) in v.fields {
                        if let Some(dep) = self.type_to_dep_key(&fty) {
                            deps.push(dep);
                        }
                    }
                }
            }
            TypeKey::MapEntry(k, v) => {
                if let Some(dep) = self.type_to_dep_key(k) {
                    deps.push(dep);
                }
                if let Some(dep) = self.type_to_dep_key(v) {
                    deps.push(dep);
                }
            }
            TypeKey::SetEntry(inner) | TypeKey::Option(inner) | TypeKey::TaskCore(inner) => {
                if let Some(dep) = self.type_to_dep_key(inner) {
                    deps.push(dep);
                }
            }
            TypeKey::Result(ok, err) | TypeKey::Try(ok, err) => {
                if let Some(dep) = self.type_to_dep_key(ok) {
                    deps.push(dep);
                }
                if let Some(dep) = self.type_to_dep_key(err) {
                    deps.push(dep);
                }
            }
        }

        for dep in deps {
            self.emit_composite_key_dfs(&dep, visited);
        }

        match key {
            TypeKey::Struct(name) => {
                let sname = format!("MnS_{}", sanitize_ident(name));
                let fields = self.struct_fields(&Type::Struct(name.clone()));
                self.emit_struct_def_fields(&sname, &fields);
            }
            TypeKey::GenericStruct(name, args) => {
                let ty = Type::GenericStruct(name.clone(), args.clone());
                let sname = self.c_type_id(&ty);
                let fields = self.struct_fields(&ty);
                self.emit_struct_def_fields(&sname, &fields);
            }
            TypeKey::Enum(name) => {
                let sname = sanitize_ident(name);
                let variants = self.enum_variants(&Type::Enum(name.clone()), false);
                self.emit_enum_struct_def(&sname, &variants, false);
            }
            TypeKey::GenericEnum(name, args) => {
                let ty = Type::GenericEnum(name.clone(), args.clone());
                let full_id = self.c_type_id(&ty);
                let sname = full_id.strip_prefix("MnE_").unwrap_or(&full_id);
                let variants = self.enum_variants(&ty, false);
                self.emit_enum_struct_def(sname, &variants, false);
            }
            TypeKey::Error(name) => {
                let sname = sanitize_ident(name);
                let variants = self.enum_variants(&Type::Error(name.clone()), true);
                self.emit_enum_struct_def(&sname, &variants, true);
            }
            TypeKey::MapEntry(k, v) => {
                let kid = self.c_type_id(k);
                let vid = self.c_type_id(v);
                let kc = self.c_type(k);
                let vc = self.c_type(v);
                let _ = writeln!(
                    self.out,
                    "struct MnMapEntry_{kid}_{vid} {{\n    uint8_t state;\n    {kc} key;\n    {vc} val;\n}};\n"
                );
            }
            TypeKey::SetEntry(inner) => {
                let tid = self.c_type_id(inner);
                let tc = self.c_type(inner);
                let _ = writeln!(
                    self.out,
                    "struct MnSetEntry_{tid} {{\n    uint8_t state;\n    {tc} key;\n}};\n"
                );
            }
            TypeKey::Option(inner) => {
                let inner_id = self.c_type_id(inner);
                let inner_c = self.c_type(inner);
                let _ = writeln!(
                    self.out,
                    "struct MnOpt_{inner_id} {{\n    bool is_some;\n    {inner_c} val;\n}};\n"
                );
            }
            TypeKey::Result(ok, err) => {
                let ok_id = self.c_type_id(ok);
                let err_id = self.c_type_id(err);
                let ok_c = self.c_type(ok);
                let err_c = self.c_type(err);
                let _ = writeln!(
                    self.out,
                    "struct MnRes_{ok_id}_{err_id} {{\n    bool is_err;\n    union {{\n        {ok_c} ok;\n        {err_c} err;\n    }} val;\n}};\n"
                );
            }
            TypeKey::Try(ret, err) => {
                let tname = self.c_try_type(ret, err);
                let ret_c = self.c_type(ret);
                let err_c = self.c_type(err);
                let _ = writeln!(
                    self.out,
                    "struct {tname} {{\n    bool is_err;\n    union {{\n        {ret_c} ok;\n        {err_c} err;\n    }} val;\n}};\n"
                );
            }
            TypeKey::TaskCore(inner) => {
                let tid = self.c_type_id(inner);
                let tc = self.c_type(inner);
                let _ = writeln!(
                    self.out,
                    "struct _MnTaskCore_{tid} {{\n    pthread_t thread;\n    bool joined;\n    {tc} result;\n}};\n"
                );
            }
        }
    }

    fn emit_struct_def_fields(&mut self, c_struct_name: &str, fields: &[(String, Type)]) {
        let _ = writeln!(self.out, "struct {} {{", c_struct_name);
        if fields.is_empty() {
            let _ = writeln!(self.out, "    uint8_t _unit;");
        } else {
            for (fname, fty) in fields {
                let _ = writeln!(
                    self.out,
                    "    {} mn_f_{};",
                    self.c_type(fty),
                    sanitize_ident(fname)
                );
            }
        }
        let _ = writeln!(self.out, "}};\n");
    }

    fn emit_enum_struct_def(&mut self, sname: &str, variants: &[VariantInfo], is_error: bool) {
        let struct_prefix = if is_error { "MnErr" } else { "MnE" };
        let tag_prefix = if is_error { "MnErrTag" } else { "MnTag" };
        let has_payload = variants.iter().any(|v| !v.fields.is_empty());

        let _ = writeln!(self.out, "struct {}_{} {{", struct_prefix, sname);
        let _ = writeln!(self.out, "    {}_{} tag;", tag_prefix, sname);
        if has_payload {
            let _ = writeln!(self.out, "    union {{");
            for v in variants {
                if v.fields.is_empty() {
                    continue;
                }
                let _ = writeln!(self.out, "        struct {{");
                for (fname, fty) in &v.fields {
                    let _ = writeln!(
                        self.out,
                        "            {} mn_f_{};",
                        self.c_type(fty),
                        sanitize_ident(fname)
                    );
                }
                let _ = writeln!(self.out, "        }} {};", sanitize_ident(&v.name));
            }
            let _ = writeln!(self.out, "    }} payload;");
        }
        let _ = writeln!(self.out, "}};\n");
    }

    fn collect_all_retain_drop_types(&self) -> BTreeMap<String, Type> {
        let mut all: BTreeMap<String, Type> = BTreeMap::new();
        for inner in self.lists.values() {
            let t = Type::List(Box::new(self.canonical_type(inner)));
            all.insert(self.c_type_id(&t), t);
        }
        for (k, v) in self.maps.values() {
            let t = Type::Map(
                Box::new(self.canonical_type(k)),
                Box::new(self.canonical_type(v)),
            );
            all.insert(self.c_type_id(&t), t);
        }
        for inner in self.sets.values() {
            let t = Type::Set(Box::new(self.canonical_type(inner)));
            all.insert(self.c_type_id(&t), t);
        }
        for inner in self.options.values() {
            let c = self.canonical_type(inner);
            if c != Type::Str && c != Type::Int {
                let t = Type::Option(Box::new(c));
                all.insert(self.c_type_id(&t), t);
            }
        }
        for (ok, err) in self.results.values() {
            let t = Type::Result(
                Box::new(self.canonical_type(ok)),
                Box::new(self.canonical_type(err)),
            );
            all.insert(self.c_type_id(&t), t);
        }
        for (name, info) in &self.checked.structs {
            if info.type_params.is_empty() {
                let t = Type::Struct(name.clone());
                all.insert(self.c_type_id(&t), t);
            }
        }
        for (id, (name, args)) in &self.generic_structs {
            all.insert(
                id.clone(),
                Type::GenericStruct(name.clone(), args.clone()),
            );
        }
        for (name, info) in &self.checked.enums {
            if info.type_params.is_empty() {
                let t = Type::Enum(name.clone());
                all.insert(self.c_type_id(&t), t);
            }
        }
        for (id, (name, args)) in &self.generic_enums {
            all.insert(
                id.clone(),
                Type::GenericEnum(name.clone(), args.clone()),
            );
        }
        for name in self.checked.errors.keys() {
            let t = Type::Error(name.clone());
            all.insert(self.c_type_id(&t), t);
        }
        all
    }

    fn emit_retain_drop_helpers(&mut self) {
        let all = self.collect_all_retain_drop_types();

        // Forward declarations
        for (id, ty) in &all {
            let ct = self.c_type(ty);
            let _ = writeln!(self.out, "static inline {ct} mn_retain_{id}({ct} _v);");
            let _ = writeln!(self.out, "static inline void mn_drop_{id}({ct} _v);");
        }
        for (ret, err) in self.tries.values() {
            let tid = self.c_try_type(ret, err);
            let _ = writeln!(self.out, "static inline {tid} mn_retain_{tid}({tid} _v);");
            let _ = writeln!(self.out, "static inline void mn_drop_{tid}({tid} _v);");
        }
        if !all.is_empty() || !self.tries.is_empty() {
            self.out.push('\n');
        }

        // Definitions
        for (id, ty) in all {
            self.emit_retain_fn(&id, &ty);
            self.emit_drop_fn(&id, &ty);
        }
        let tries: Vec<(Type, Type)> = self.tries.values().cloned().collect();
        for (ret, err) in tries {
            let tid = self.c_try_type(&ret, &err);
            let r_ret = self.retain_expr(&ret, "_v.val.ok");
            let r_err = self.retain_expr(&err, "_v.val.err");
            let _ = writeln!(
                self.out,
                "static inline {tid} mn_retain_{tid}({tid} _v) {{\n    if (!_v.is_err) {{ _v.val.ok = {r_ret}; }} else {{ _v.val.err = {r_err}; }}\n    return _v;\n}}\n"
            );
            let d_ret = self.drop_stmt(&ret, "_v.val.ok");
            let d_err = self.drop_stmt(&err, "_v.val.err");
            let _ = writeln!(self.out, "static inline void mn_drop_{tid}({tid} _v) {{");
            if d_ret.is_none() && d_err.is_none() {
                let _ = writeln!(self.out, "    (void)_v;");
            } else {
                let _ = writeln!(self.out, "    if (!_v.is_err) {{");
                if let Some(ds) = d_ret {
                    let _ = writeln!(self.out, "        {ds}");
                }
                let _ = writeln!(self.out, "    }} else {{");
                if let Some(ds) = d_err {
                    let _ = writeln!(self.out, "        {ds}");
                }
                let _ = writeln!(self.out, "    }}");
            }
            let _ = writeln!(self.out, "}}\n");
        }
    }

    fn emit_retain_fn(&mut self, id: &str, ty: &Type) {
        let ct = self.c_type(ty);
        let canon = self.canonical_type(ty);
        let _ = writeln!(self.out, "static inline {ct} mn_retain_{id}({ct} _v) {{");
        match &canon {
            Type::List(inner) => {
                let ict = self.c_type(inner);
                let ret_elem = self.retain_expr(inner, "_v.data[_i]");
                let _ = writeln!(
                    self.out,
                    r#"    {ct} _out = {{ NULL, _v.len, _v.len }};
    if (_v.len > 0) {{
        _out.data = ({ict}*)malloc((size_t)_v.len * sizeof({ict}));
        if (!_out.data) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
        for (int64_t _i = 0; _i < _v.len; _i++) {{
            _out.data[_i] = {ret_elem};
        }}
    }}
    return _out;
}}
"#
                );
                return;
            }
            Type::Map(k, v) => {
                let kid = self.c_type_id(k);
                let vid = self.c_type_id(v);
                let rk = self.retain_expr(k, "_v.entries[_i].key");
                let rv = self.retain_expr(v, "_v.entries[_i].val");
                let _ = writeln!(
                    self.out,
                    r#"    {ct} _out = {{ NULL, 0, 0, _v.cap }};
    if (_v.cap > 0) {{
        _out.entries = (MnMapEntry_{kid}_{vid}*)calloc((size_t)_v.cap, sizeof(MnMapEntry_{kid}_{vid}));
        if (!_out.entries) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
        for (int64_t _i = 0; _i < _v.cap; _i++) {{
            if (_v.entries[_i].state == 1) {{
                _out.entries[_i].state = 1;
                _out.entries[_i].key = {rk};
                _out.entries[_i].val = {rv};
            }}
        }}
        _out.len = _v.len;
        _out.used = _v.len;
    }}
    return _out;
}}
"#
                );
                return;
            }
            Type::Set(inner) => {
                let tid = self.c_type_id(inner);
                let rk = self.retain_expr(inner, "_v.entries[_i].key");
                let _ = writeln!(
                    self.out,
                    r#"    {ct} _out = {{ NULL, 0, 0, _v.cap }};
    if (_v.cap > 0) {{
        _out.entries = (MnSetEntry_{tid}*)calloc((size_t)_v.cap, sizeof(MnSetEntry_{tid}));
        if (!_out.entries) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
        for (int64_t _i = 0; _i < _v.cap; _i++) {{
            if (_v.entries[_i].state == 1) {{
                _out.entries[_i].state = 1;
                _out.entries[_i].key = {rk};
            }}
        }}
        _out.len = _v.len;
        _out.used = _v.len;
    }}
    return _out;
}}
"#
                );
                return;
            }
            Type::Option(inner) => {
                if self.type_needs_drop(inner) {
                    let r = self.retain_expr(inner, "_v.val");
                    let _ = writeln!(self.out, "    if (_v.is_some) {{ _v.val = {r}; }}");
                }
            }
            Type::Result(ok, err) => {
                if self.type_needs_drop(ok) || self.type_needs_drop(err) {
                    let ro = self.retain_expr(ok, "_v.val.ok");
                    let re = self.retain_expr(err, "_v.val.err");
                    let _ = writeln!(
                        self.out,
                        "    if (!_v.is_err) {{ _v.val.ok = {ro}; }} else {{ _v.val.err = {re}; }}"
                    );
                }
            }
            Type::Struct(_) | Type::GenericStruct(_, _) => {
                for (fname, fty) in self.struct_fields(&canon) {
                    if self.type_needs_drop(&fty) {
                        let sf = sanitize_ident(&fname);
                        let rf = self.retain_expr(&fty, &format!("_v.mn_f_{sf}"));
                        let _ = writeln!(self.out, "    _v.mn_f_{sf} = {rf};");
                    }
                }
            }
            Type::Enum(_) | Type::GenericEnum(_, _) => {
                let sname = id.strip_prefix("MnE_").unwrap_or(id).to_string();
                let variants = self.enum_variants(&canon, false);
                self.emit_enum_retain_body(&sname, &variants, false);
            }
            Type::Error(_) => {
                let sname = id.strip_prefix("MnErr_").unwrap_or(id).to_string();
                let variants = self.enum_variants(&canon, true);
                self.emit_enum_retain_body(&sname, &variants, true);
            }
            _ => {}
        }
        let _ = writeln!(self.out, "    return _v;\n}}\n");
    }

    fn emit_enum_retain_body(&mut self, sname: &str, variants: &[VariantInfo], is_error: bool) {
        let tag_prefix = if is_error { "MnErrTag" } else { "MnTag" };
        let has_any = variants
            .iter()
            .any(|v| v.fields.iter().any(|(_, fty)| self.type_needs_drop(fty)));
        if !has_any {
            return;
        }
        let _ = writeln!(self.out, "    switch (_v.tag) {{");
        for v in variants {
            let vname = sanitize_ident(&v.name);
            if !v.fields.iter().any(|(_, fty)| self.type_needs_drop(fty)) {
                continue;
            }
            let _ = writeln!(self.out, "        case {tag_prefix}_{sname}_{vname}:");
            for (fname, fty) in &v.fields {
                if self.type_needs_drop(fty) {
                    let sf = sanitize_ident(fname);
                    let rf = self.retain_expr(fty, &format!("_v.payload.{vname}.mn_f_{sf}"));
                    let _ = writeln!(
                        self.out,
                        "            _v.payload.{vname}.mn_f_{sf} = {rf};"
                    );
                }
            }
            let _ = writeln!(self.out, "            break;");
        }
        let _ = writeln!(self.out, "        default: break;");
        let _ = writeln!(self.out, "    }}");
    }

    fn emit_drop_fn(&mut self, id: &str, ty: &Type) {
        let ct = self.c_type(ty);
        let canon = self.canonical_type(ty);
        let _ = writeln!(self.out, "static inline void mn_drop_{id}({ct} _v) {{");
        match &canon {
            Type::List(inner) => {
                if let Some(ds) = self.drop_stmt(inner, "_v.data[_i]") {
                    let _ = writeln!(
                        self.out,
                        "    if (_v.data != NULL) {{\n        for (int64_t _i = 0; _i < _v.len; _i++) {{\n            {ds}\n        }}\n        free(_v.data);\n    }}"
                    );
                } else {
                    let _ = writeln!(self.out, "    free(_v.data);");
                }
            }
            Type::Map(k, v) => {
                let dk = self.drop_stmt(k, "_v.entries[_i].key");
                let dv = self.drop_stmt(v, "_v.entries[_i].val");
                if dk.is_some() || dv.is_some() {
                    let _ = writeln!(self.out, "    if (_v.entries != NULL) {{");
                    let _ = writeln!(self.out, "        for (int64_t _i = 0; _i < _v.cap; _i++) {{");
                    let _ = writeln!(self.out, "            if (_v.entries[_i].state == 1) {{");
                    if let Some(s) = dk {
                        let _ = writeln!(self.out, "                {s}");
                    }
                    if let Some(s) = dv {
                        let _ = writeln!(self.out, "                {s}");
                    }
                    let _ = writeln!(self.out, "            }}");
                    let _ = writeln!(self.out, "        }}");
                    let _ = writeln!(self.out, "        free(_v.entries);");
                    let _ = writeln!(self.out, "    }}");
                } else {
                    let _ = writeln!(self.out, "    free(_v.entries);");
                }
            }
            Type::Set(inner) => {
                if let Some(dk) = self.drop_stmt(inner, "_v.entries[_i].key") {
                    let _ = writeln!(self.out, "    if (_v.entries != NULL) {{");
                    let _ = writeln!(self.out, "        for (int64_t _i = 0; _i < _v.cap; _i++) {{");
                    let _ = writeln!(self.out, "            if (_v.entries[_i].state == 1) {{");
                    let _ = writeln!(self.out, "                {dk}");
                    let _ = writeln!(self.out, "            }}");
                    let _ = writeln!(self.out, "        }}");
                    let _ = writeln!(self.out, "        free(_v.entries);");
                    let _ = writeln!(self.out, "    }}");
                } else {
                    let _ = writeln!(self.out, "    free(_v.entries);");
                }
            }
            Type::Option(inner) => {
                if let Some(ds) = self.drop_stmt(inner, "_v.val") {
                    let _ = writeln!(self.out, "    if (_v.is_some) {{ {ds} }}");
                } else {
                    let _ = writeln!(self.out, "    (void)_v;");
                }
            }
            Type::Result(ok, err) => {
                let d_ok = self.drop_stmt(ok, "_v.val.ok");
                let d_err = self.drop_stmt(err, "_v.val.err");
                if d_ok.is_none() && d_err.is_none() {
                    let _ = writeln!(self.out, "    (void)_v;");
                } else {
                    let _ = writeln!(self.out, "    if (!_v.is_err) {{");
                    if let Some(ds) = d_ok {
                        let _ = writeln!(self.out, "        {ds}");
                    }
                    let _ = writeln!(self.out, "    }} else {{");
                    if let Some(ds) = d_err {
                        let _ = writeln!(self.out, "        {ds}");
                    }
                    let _ = writeln!(self.out, "    }}");
                }
            }
            Type::Struct(_) | Type::GenericStruct(_, _) => {
                let mut any = false;
                for (fname, fty) in self.struct_fields(&canon) {
                    if let Some(ds) = self.drop_stmt(&fty, &format!("_v.mn_f_{}", sanitize_ident(&fname))) {
                        let _ = writeln!(self.out, "    {ds}");
                        any = true;
                    }
                }
                if !any {
                    let _ = writeln!(self.out, "    (void)_v;");
                }
            }
            Type::Enum(_) | Type::GenericEnum(_, _) => {
                let sname = id.strip_prefix("MnE_").unwrap_or(id).to_string();
                let variants = self.enum_variants(&canon, false);
                self.emit_enum_drop_body(&sname, &variants, false);
            }
            Type::Error(_) => {
                let sname = id.strip_prefix("MnErr_").unwrap_or(id).to_string();
                let variants = self.enum_variants(&canon, true);
                self.emit_enum_drop_body(&sname, &variants, true);
            }
            _ => {
                let _ = writeln!(self.out, "    (void)_v;");
            }
        }
        let _ = writeln!(self.out, "}}\n");
    }

    fn emit_enum_drop_body(&mut self, sname: &str, variants: &[VariantInfo], is_error: bool) {
        let tag_prefix = if is_error { "MnErrTag" } else { "MnTag" };
        let has_any = variants
            .iter()
            .any(|v| v.fields.iter().any(|(_, fty)| self.type_needs_drop(fty)));
        if !has_any {
            let _ = writeln!(self.out, "    (void)_v;");
            return;
        }
        let _ = writeln!(self.out, "    switch (_v.tag) {{");
        for v in variants {
            let vname = sanitize_ident(&v.name);
            if !v.fields.iter().any(|(_, fty)| self.type_needs_drop(fty)) {
                continue;
            }
            let _ = writeln!(self.out, "        case {tag_prefix}_{sname}_{vname}:");
            for (fname, fty) in &v.fields {
                if let Some(ds) =
                    self.drop_stmt(fty, &format!("_v.payload.{vname}.mn_f_{}", sanitize_ident(fname)))
                {
                    let _ = writeln!(self.out, "            {ds}");
                }
            }
            let _ = writeln!(self.out, "            break;");
        }
        let _ = writeln!(self.out, "        default: break;");
        let _ = writeln!(self.out, "    }}");
    }

    fn emit_hash_eq_helpers(&mut self) {
        if self.hash_types.is_empty() {
            return;
        }
        // Collect transitive types needed for hash/eq
        let mut to_emit: BTreeMap<String, Type> = BTreeMap::new();
        let mut queue: Vec<Type> = self.hash_types.values().cloned().collect();
        while let Some(ty) = queue.pop() {
            let c = self.canonical_type(&ty);
            let id = self.c_type_id(&c);
            if to_emit.contains_key(&id) {
                continue;
            }
            to_emit.insert(id, c.clone());
            match &c {
                Type::List(inner) | Type::Set(inner) | Type::Option(inner) => {
                    queue.push((**inner).clone());
                }
                Type::Map(k, v) => {
                    queue.push((**k).clone());
                    queue.push((**v).clone());
                }
                Type::Result(ok, err) => {
                    queue.push((**ok).clone());
                    queue.push((**err).clone());
                }
                Type::Struct(_) | Type::GenericStruct(_, _) => {
                    for (_, fty) in self.struct_fields(&c) {
                        queue.push(fty);
                    }
                }
                Type::Enum(_) | Type::GenericEnum(_, _) => {
                    for v in self.enum_variants(&c, false) {
                        for (_, fty) in v.fields {
                            queue.push(fty);
                        }
                    }
                }
                Type::Error(_) => {
                    for v in self.enum_variants(&c, true) {
                        for (_, fty) in v.fields {
                            queue.push(fty);
                        }
                    }
                }
                _ => {}
            }
        }

        // Forward declarations
        for (id, ty) in &to_emit {
            let ct = self.c_type(ty);
            let _ = writeln!(self.out, "static inline uint64_t mn_hash_{id}({ct} _k);");
            let _ = writeln!(self.out, "static inline bool mn_key_eq_{id}({ct} _a, {ct} _b);");
        }
        self.out.push('\n');

        let mix = "((_h ^ (_h >> 30)) * 0xbf58476d1ce4e5b9ULL)";
        let _ = mix;
        for (id, ty) in to_emit {
            let ct = self.c_type(&ty);
            // Hash function
            let _ = writeln!(self.out, "static inline uint64_t mn_hash_{id}({ct} _k) {{");
            match &ty {
                Type::Int | Type::Int32 | Type::Byte | Type::Bool | Type::Unit | Type::Unknown => {
                    let _ = writeln!(
                        self.out,
                        "    uint64_t _x = (uint64_t)_k;\n    _x = (_x ^ (_x >> 30)) * 0xbf58476d1ce4e5b9ULL;\n    _x = (_x ^ (_x >> 27)) * 0x94d049bb133111ebULL;\n    return _x ^ (_x >> 31);"
                    );
                }
                Type::Float => {
                    let _ = writeln!(
                        self.out,
                        "    double _norm = (_k == 0.0) ? 0.0 : _k;\n    uint64_t _x = 0;\n    memcpy(&_x, &_norm, sizeof(double));\n    _x = (_x ^ (_x >> 30)) * 0xbf58476d1ce4e5b9ULL;\n    return _x ^ (_x >> 31);"
                    );
                }
                Type::Str => {
                    let _ = writeln!(
                        self.out,
                        "    uint64_t _h = 14695981039346656037ULL;\n    for (int64_t _i = 0; _i < _k.len; _i++) {{\n        _h ^= (uint8_t)_k.data[_i];\n        _h *= 1099511628211ULL;\n    }}\n    return _h;"
                    );
                }
                Type::Struct(_) | Type::GenericStruct(_, _) => {
                    let fields = self.struct_fields(&ty);
                    let _ = writeln!(self.out, "    uint64_t _h = 0x9e3779b97f4a7c15ULL;");
                    if fields.is_empty() {
                        let _ = writeln!(self.out, "    (void)_k;");
                    }
                    for (fname, fty) in &fields {
                        let fid = self.c_type_id(fty);
                        let sf = sanitize_ident(fname);
                        let _ = writeln!(
                            self.out,
                            "    _h ^= mn_hash_{fid}(_k.mn_f_{sf}) + 0x9e3779b97f4a7c15ULL + (_h << 6) + (_h >> 2);"
                        );
                    }
                    let _ = writeln!(self.out, "    return _h;");
                }
                Type::Option(inner) => {
                    let iid = self.c_type_id(inner);
                    let _ = writeln!(
                        self.out,
                        "    if (!_k.is_some) return 0x123456789abcdef0ULL;\n    return mn_hash_{iid}(_k.val) ^ 0x9e3779b97f4a7c15ULL;"
                    );
                }
                _ => {
                    let _ = writeln!(self.out, "    (void)_k;\n    return 0x9e3779b97f4a7c15ULL;");
                }
            }
            let _ = writeln!(self.out, "}}\n");

            // Equality function
            let _ = writeln!(self.out, "static inline bool mn_key_eq_{id}({ct} _a, {ct} _b) {{");
            match &ty {
                Type::Int | Type::Int32 | Type::Byte | Type::Float | Type::Bool | Type::Unit | Type::Unknown => {
                    let _ = writeln!(self.out, "    return _a == _b;");
                }
                Type::Str => {
                    let _ = writeln!(self.out, "    return mn_str_eq(_a, _b);");
                }
                Type::Struct(_) | Type::GenericStruct(_, _) => {
                    let fields = self.struct_fields(&ty);
                    if fields.is_empty() {
                        let _ = writeln!(self.out, "    (void)_a; (void)_b;\n    return true;");
                    } else {
                        for (fname, fty) in &fields {
                            let fid = self.c_type_id(fty);
                            let sf = sanitize_ident(fname);
                            let _ = writeln!(
                                self.out,
                                "    if (!mn_key_eq_{fid}(_a.mn_f_{sf}, _b.mn_f_{sf})) return false;"
                            );
                        }
                        let _ = writeln!(self.out, "    return true;");
                    }
                }
                Type::Option(inner) => {
                    let iid = self.c_type_id(inner);
                    let _ = writeln!(
                        self.out,
                        "    if (_a.is_some != _b.is_some) return false;\n    if (!_a.is_some) return true;\n    return mn_key_eq_{iid}(_a.val, _b.val);"
                    );
                }
                _ => {
                    let _ = writeln!(self.out, "    (void)_a; (void)_b;\n    return true;");
                }
            }
            let _ = writeln!(self.out, "}}\n");
        }
    }

    fn emit_collection_helpers(&mut self) {
        // Lists
        let lists: Vec<Type> = self.lists.values().cloned().collect();
        for inner in lists {
            let id = self.c_type_id(&inner);
            let ct = self.c_type(&inner);
            let opt_t = format!("MnOpt_{id}");
            let ret_push = self.retain_expr(&inner, "_v");
            let ret_get = self.retain_expr(&inner, "_l.data[_i]");

            let _ = writeln!(
                self.out,
                r#"static inline MnList_{id} mn_list_{id}_new(void) {{
    MnList_{id} _l = {{ NULL, 0, 0 }};
    return _l;
}}

static inline MnList_{id} mn_list_{id}_clone(MnList_{id} _l) {{
    return mn_retain_MnList_{id}(_l);
}}

static inline void mn_list_{id}_push(MnList_{id}* _l, {ct} _v) {{
    if (_l->len >= _l->cap) {{
        int64_t _ncap = (_l->cap == 0) ? 8 : (_l->cap * 2);
        {ct}* _ndata = ({ct}*)realloc(_l->data, (size_t)_ncap * sizeof({ct}));
        if (!_ndata) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
        _l->data = _ndata;
        _l->cap = _ncap;
    }}
    _l->data[_l->len++] = {ret_push};
}}

static inline {opt_t} mn_list_{id}_get(MnList_{id} _l, int64_t _i) {{
    {opt_t} _r = {{0}};
    if (_i < 0 || _i >= _l.len) {{
        _r.is_some = false;
        return _r;
    }}
    _r.is_some = true;
    _r.val = {ret_get};
    return _r;
}}

static inline int64_t mn_list_{id}_len(MnList_{id} _l) {{
    return _l.len;
}}
"#
            );
        }

        // Maps
        let maps: Vec<(Type, Type)> = self.maps.values().cloned().collect();
        for (k, v) in maps {
            let kid = self.c_type_id(&k);
            let vid = self.c_type_id(&v);
            let kc = self.c_type(&k);
            let vc = self.c_type(&v);
            let map_t = format!("MnMap_{kid}_{vid}");
            let entry_t = format!("MnMapEntry_{kid}_{vid}");
            let opt_v = format!("MnOpt_{vid}");
            let list_k = format!("MnList_{kid}");
            let ret_k = self.retain_expr(&k, "_k");
            let ret_v = self.retain_expr(&v, "_v");
            let ret_got = self.retain_expr(&v, "_m.entries[_idx].val");
            let drop_old_v = self.drop_stmt(&v, "_m->entries[_idx].val").unwrap_or_default();
            let drop_rem_k = self.drop_stmt(&k, "_m->entries[_idx].key").unwrap_or_default();
            let drop_rem_v = self.drop_stmt(&v, "_m->entries[_idx].val").unwrap_or_default();

            let _ = writeln!(
                self.out,
                r#"static inline {map_t} mn_map_{kid}_{vid}_new(void) {{
    {map_t} _m = {{ NULL, 0, 0, 0 }};
    return _m;
}}

static inline void _mn_map_{kid}_{vid}_rehash({map_t}* _m, int64_t _ncap) {{
    {entry_t}* _nentries = ({entry_t}*)calloc((size_t)_ncap, sizeof({entry_t}));
    if (!_nentries) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    for (int64_t _i = 0; _i < _m->cap; _i++) {{
        if (_m->entries[_i].state == 1) {{
            uint64_t _h = mn_hash_{kid}(_m->entries[_i].key);
            int64_t _idx = (int64_t)(_h & (uint64_t)(_ncap - 1));
            while (_nentries[_idx].state == 1) {{
                _idx = (_idx + 1) & (_ncap - 1);
            }}
            _nentries[_idx] = _m->entries[_i];
        }}
    }}
    free(_m->entries);
    _m->entries = _nentries;
    _m->cap = _ncap;
    _m->used = _m->len;
}}

static inline uint8_t mn_map_{kid}_{vid}_set({map_t}* _m, {kc} _k, {vc} _v) {{
    if (_m->cap == 0) {{
        _mn_map_{kid}_{vid}_rehash(_m, 8);
    }} else if ((_m->used + 1) * 10 >= _m->cap * 7) {{
        int64_t _ncap = (_m->len * 2 >= _m->cap) ? (_m->cap * 2) : _m->cap;
        _mn_map_{kid}_{vid}_rehash(_m, _ncap);
    }}
    uint64_t _h = mn_hash_{kid}(_k);
    int64_t _idx = (int64_t)(_h & (uint64_t)(_m->cap - 1));
    int64_t _tomb = -1;
    for (;;) {{
        uint8_t _st = _m->entries[_idx].state;
        if (_st == 0) {{
            int64_t _ins = (_tomb >= 0) ? _tomb : _idx;
            if (_tomb < 0) _m->used++;
            _m->entries[_ins].state = 1;
            _m->entries[_ins].key = {ret_k};
            _m->entries[_ins].val = {ret_v};
            _m->len++;
            return 0;
        }} else if (_st == 1) {{
            if (mn_key_eq_{kid}(_m->entries[_idx].key, _k)) {{
                {vc} _nv = {ret_v};
                {drop_old_v}
                _m->entries[_idx].val = _nv;
                return 0;
            }}
        }} else if (_tomb < 0) {{
            _tomb = _idx;
        }}
        _idx = (_idx + 1) & (_m->cap - 1);
    }}
}}

static inline {opt_v} mn_map_{kid}_{vid}_get({map_t} _m, {kc} _k) {{
    {opt_v} _r = {{0}};
    if (_m.len == 0 || _m.cap == 0) return _r;
    uint64_t _h = mn_hash_{kid}(_k);
    int64_t _idx = (int64_t)(_h & (uint64_t)(_m.cap - 1));
    for (;;) {{
        uint8_t _st = _m.entries[_idx].state;
        if (_st == 0) return _r;
        if (_st == 1 && mn_key_eq_{kid}(_m.entries[_idx].key, _k)) {{
            _r.is_some = true;
            _r.val = {ret_got};
            return _r;
        }}
        _idx = (_idx + 1) & (_m.cap - 1);
    }}
}}

static inline bool mn_map_{kid}_{vid}_has({map_t} _m, {kc} _k) {{
    if (_m.len == 0 || _m.cap == 0) return false;
    uint64_t _h = mn_hash_{kid}(_k);
    int64_t _idx = (int64_t)(_h & (uint64_t)(_m.cap - 1));
    for (;;) {{
        uint8_t _st = _m.entries[_idx].state;
        if (_st == 0) return false;
        if (_st == 1 && mn_key_eq_{kid}(_m.entries[_idx].key, _k)) return true;
        _idx = (_idx + 1) & (_m.cap - 1);
    }}
}}

static inline bool mn_map_{kid}_{vid}_remove({map_t}* _m, {kc} _k) {{
    if (_m->len == 0 || _m->cap == 0) return false;
    uint64_t _h = mn_hash_{kid}(_k);
    int64_t _idx = (int64_t)(_h & (uint64_t)(_m->cap - 1));
    for (;;) {{
        uint8_t _st = _m->entries[_idx].state;
        if (_st == 0) return false;
        if (_st == 1 && mn_key_eq_{kid}(_m->entries[_idx].key, _k)) {{
            {drop_rem_k}
            {drop_rem_v}
            _m->entries[_idx].state = 2;
            _m->len--;
            return true;
        }}
        _idx = (_idx + 1) & (_m->cap - 1);
    }}
}}

static inline int64_t mn_map_{kid}_{vid}_len({map_t} _m) {{
    return _m.len;
}}

static inline {list_k} mn_map_{kid}_{vid}_keys({map_t} _m) {{
    {list_k} _out = mn_list_{kid}_new();
    for (int64_t _i = 0; _i < _m.cap; _i++) {{
        if (_m.entries[_i].state == 1) {{
            mn_list_{kid}_push(&_out, _m.entries[_i].key);
        }}
    }}
    return _out;
}}
"#
            );
        }

        // Sets
        let sets: Vec<Type> = self.sets.values().cloned().collect();
        for inner in sets {
            let tid = self.c_type_id(&inner);
            let tc = self.c_type(&inner);
            let set_t = format!("MnSet_{tid}");
            let entry_t = format!("MnSetEntry_{tid}");
            let ret_k = self.retain_expr(&inner, "_v");
            let drop_k = self.drop_stmt(&inner, "_s->entries[_idx].key").unwrap_or_default();

            let _ = writeln!(
                self.out,
                r#"static inline {set_t} mn_set_{tid}_new(void) {{
    {set_t} _s = {{ NULL, 0, 0, 0 }};
    return _s;
}}

static inline void _mn_set_{tid}_rehash({set_t}* _s, int64_t _ncap) {{
    {entry_t}* _nentries = ({entry_t}*)calloc((size_t)_ncap, sizeof({entry_t}));
    if (!_nentries) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    for (int64_t _i = 0; _i < _s->cap; _i++) {{
        if (_s->entries[_i].state == 1) {{
            uint64_t _h = mn_hash_{tid}(_s->entries[_i].key);
            int64_t _idx = (int64_t)(_h & (uint64_t)(_ncap - 1));
            while (_nentries[_idx].state == 1) {{
                _idx = (_idx + 1) & (_ncap - 1);
            }}
            _nentries[_idx] = _s->entries[_i];
        }}
    }}
    free(_s->entries);
    _s->entries = _nentries;
    _s->cap = _ncap;
    _s->used = _s->len;
}}

static inline bool mn_set_{tid}_insert({set_t}* _s, {tc} _v) {{
    if (_s->cap == 0) {{
        _mn_set_{tid}_rehash(_s, 8);
    }} else if ((_s->used + 1) * 10 >= _s->cap * 7) {{
        int64_t _ncap = (_s->len * 2 >= _s->cap) ? (_s->cap * 2) : _s->cap;
        _mn_set_{tid}_rehash(_s, _ncap);
    }}
    uint64_t _h = mn_hash_{tid}(_v);
    int64_t _idx = (int64_t)(_h & (uint64_t)(_s->cap - 1));
    int64_t _tomb = -1;
    for (;;) {{
        uint8_t _st = _s->entries[_idx].state;
        if (_st == 0) {{
            int64_t _ins = (_tomb >= 0) ? _tomb : _idx;
            if (_tomb < 0) _s->used++;
            _s->entries[_ins].state = 1;
            _s->entries[_ins].key = {ret_k};
            _s->len++;
            return true;
        }} else if (_st == 1) {{
            if (mn_key_eq_{tid}(_s->entries[_idx].key, _v)) {{
                return false;
            }}
        }} else if (_tomb < 0) {{
            _tomb = _idx;
        }}
        _idx = (_idx + 1) & (_s->cap - 1);
    }}
}}

static inline bool mn_set_{tid}_has({set_t} _s, {tc} _v) {{
    if (_s.len == 0 || _s.cap == 0) return false;
    uint64_t _h = mn_hash_{tid}(_v);
    int64_t _idx = (int64_t)(_h & (uint64_t)(_s.cap - 1));
    for (;;) {{
        uint8_t _st = _s.entries[_idx].state;
        if (_st == 0) return false;
        if (_st == 1 && mn_key_eq_{tid}(_s.entries[_idx].key, _v)) return true;
        _idx = (_idx + 1) & (_s.cap - 1);
    }}
}}

static inline bool mn_set_{tid}_remove({set_t}* _s, {tc} _v) {{
    if (_s->len == 0 || _s->cap == 0) return false;
    uint64_t _h = mn_hash_{tid}(_v);
    int64_t _idx = (int64_t)(_h & (uint64_t)(_s->cap - 1));
    for (;;) {{
        uint8_t _st = _s->entries[_idx].state;
        if (_st == 0) return false;
        if (_st == 1 && mn_key_eq_{tid}(_s->entries[_idx].key, _v)) {{
            {drop_k}
            _s->entries[_idx].state = 2;
            _s->len--;
            return true;
        }}
        _idx = (_idx + 1) & (_s->cap - 1);
    }}
}}

static inline int64_t mn_set_{tid}_len({set_t} _s) {{
    return _s.len;
}}
"#
            );
        }

        // Tasks
        let tasks: Vec<Type> = self.tasks.values().cloned().collect();
        for inner in tasks {
            let tid = self.c_type_id(&inner);
            let tc = self.c_type(&inner);
            let drop_res = self.drop_stmt(&inner, "_c->result").unwrap_or_default();
            let _ = writeln!(
                self.out,
                r#"static inline void _mn_task_cleanup_{tid}(void* _raw) {{
    _MnTaskCore_{tid}* _c = (_MnTaskCore_{tid}*)_raw;
    if (_c == NULL) return;
    if (!_c->joined) {{
        pthread_join(_c->thread, NULL);
        _c->joined = true;
        {drop_res}
    }}
    free(_c);
}}

static inline {tc} mn_task_{tid}_join(MnTask_{tid} _t) {{
    _MnTaskCore_{tid}* _c = _t._core;
    if (!_c->joined) {{
        pthread_join(_c->thread, NULL);
        _c->joined = true;
    }}
    return _c->result;
}}
"#
            );
        }
    }

    fn emit_refinement_parsers(&mut self) {
        let aliases: BTreeMap<String, TypeAliasInfo> = self
            .checked
            .type_aliases
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();

        for (name, info) in aliases {
            let Some(refinement) = &info.refinement else {
                continue;
            };
            let sname = sanitize_ident(&name);
            let base_c = self.c_type(&info.base);
            let res_c = self.c_type(&Type::Result(
                Box::new(self.canonical_type(&info.base)),
                Box::new(Type::Str),
            ));
            let parse_res_name = format!("MnRes_{}_Str", sname);
            if parse_res_name != res_c {
                let _ = writeln!(self.out, "typedef {res_c} {parse_res_name};");
            }

            let cond = match refinement {
                Refinement::Range {
                    min,
                    max,
                    inclusive,
                    ..
                } => {
                    let upper_op = if *inclusive { "<=" } else { "<" };
                    let min_s = c_int_lit(*min);
                    let max_s = c_int_lit(*max);
                    if self.canonical_type(&info.base) == Type::Float {
                        format!("(_v >= (double)({min_s}) && _v {upper_op} (double)({max_s}))")
                    } else {
                        format!("(_v >= {min_s} && _v {upper_op} {max_s})")
                    }
                }
                Refinement::Predicate {
                    target, op, value, ..
                } => {
                    let lhs = match target {
                        RefineTarget::It => "_v",
                        RefineTarget::Len => "_v.len",
                    };
                    let op_s = binop_c(*op);
                    let val_s = c_int_lit(*value);
                    if matches!(target, RefineTarget::It)
                        && self.canonical_type(&info.base) == Type::Float
                    {
                        format!("({lhs} {op_s} (double)({val_s}))")
                    } else {
                        format!("({lhs} {op_s} {val_s})")
                    }
                }
            };

            let err_msg = format!("refinement check failed: {}", name);
            let err_lit = c_str_lit(&err_msg);
            let ok_val = self.retain_expr(&info.base, "_v");
            let _ = writeln!(
                self.out,
                r#"static inline {parse_res_name} mn_parse_{sname}({base_c} _v) {{
    {parse_res_name} _r = {{0}};
    if ({cond}) {{
        _r.is_err = false;
        _r.val.ok = {ok_val};
    }} else {{
        _r.is_err = true;
        _r.val.err = {err_lit};
    }}
    return _r;
}}
"#
            );
        }
    }

    fn emit_stdlib_helpers(&mut self) {
        if self.lists.contains_key("MnStr") {
            let _ = writeln!(
                self.out,
                r#"static inline MnList_MnStr mn_env_args(MnCtx* _ctx) {{
    MnList_MnStr _out = mn_list_MnStr_new();
    if (_ctx == NULL || _ctx->argv == NULL) return _out;
    for (int _i = 1; _i < _ctx->argc; _i++) {{
        size_t _n = strlen(_ctx->argv[_i]);
        MnStr _s = mn_str_new_copy(_ctx->argv[_i], (int64_t)_n);
        mn_list_MnStr_push(&_out, _s);
        mn_drop_MnStr(_s);
    }}
    return _out;
}}

static inline MnList_MnStr mn_str_split(MnStr _s, MnStr _sep) {{
    MnList_MnStr _out = mn_list_MnStr_new();
    if (_sep.len <= 0) {{
        mn_list_MnStr_push(&_out, _s);
        return _out;
    }}
    int64_t _start = 0;
    for (int64_t _i = 0; _i <= _s.len - _sep.len; ) {{
        if (memcmp(_s.data + _i, _sep.data, (size_t)_sep.len) == 0) {{
            int64_t _seg_len = _i - _start;
            MnStr _seg = mn_str_new_copy(_s.data + _start, _seg_len);
            mn_list_MnStr_push(&_out, _seg);
            mn_drop_MnStr(_seg);
            _i += _sep.len;
            _start = _i;
        }} else {{
            _i++;
        }}
    }}
    int64_t _tail_len = _s.len - _start;
    if (_tail_len < 0) _tail_len = 0;
    MnStr _tail = mn_str_new_copy(_s.data + _start, _tail_len);
    mn_list_MnStr_push(&_out, _tail);
    mn_drop_MnStr(_tail);
    return _out;
}}

static inline MnList_MnStr mn_str_lines(MnStr _s) {{
    MnList_MnStr _out = mn_list_MnStr_new();
    if (_s.len == 0) return _out;
    int64_t _start = 0;
    for (int64_t _i = 0; _i < _s.len; _i++) {{
        if (_s.data[_i] == '\n') {{
            int64_t _end = _i;
            if (_end > _start && _s.data[_end - 1] == '\r') _end--;
            int64_t _seg_len = _end - _start;
            MnStr _seg = mn_str_new_copy(_s.data + _start, _seg_len);
            mn_list_MnStr_push(&_out, _seg);
            mn_drop_MnStr(_seg);
            _start = _i + 1;
        }}
    }}
    if (_start < _s.len) {{
        int64_t _end = _s.len;
        if (_end > _start && _s.data[_end - 1] == '\r') _end--;
        int64_t _seg_len = _end - _start;
        MnStr _seg = mn_str_new_copy(_s.data + _start, _seg_len);
        mn_list_MnStr_push(&_out, _seg);
        mn_drop_MnStr(_seg);
    }}
    return _out;
}}
"#
            );
        }

        if self.results.contains_key("MnStr_MnStr") {
            let _ = writeln!(
                self.out,
                r#"static inline MnRes_MnStr_MnStr mn_fs_read_to_str(MnCtx* _ctx, MnStr _path) {{
    (void)_ctx;
    MnRes_MnStr_MnStr _r = {{0}};
    char* _pbuf = (char*)malloc((size_t)_path.len + 1);
    if (!_pbuf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    if (_path.len > 0) memcpy(_pbuf, _path.data, (size_t)_path.len);
    _pbuf[_path.len] = '\0';
    FILE* _f = fopen(_pbuf, "rb");
    free(_pbuf);
    if (!_f) {{
        _r.is_err = true;
        _r.val.err = mn_str_lit("failed to open file for reading", 31);
        return _r;
    }}
    fseek(_f, 0, SEEK_END);
    long _sz = ftell(_f);
    fseek(_f, 0, SEEK_SET);
    if (_sz < 0) _sz = 0;
    char* _buf = NULL;
    MnStr _s = _mn_str_alloc((int64_t)_sz, &_buf);
    size_t _read = (_sz > 0) ? fread(_buf, 1, (size_t)_sz, _f) : 0;
    fclose(_f);
    _buf[_read] = '\0';
    _s.len = (int64_t)_read;
    _r.is_err = false;
    _r.val.ok = _s;
    return _r;
}}
"#
            );
        }

        if self.results.contains_key("uint8_t_MnStr") {
            let _ = writeln!(
                self.out,
                r#"static inline MnRes_uint8_t_MnStr mn_fs_write_str(MnCtx* _ctx, MnStr _path, MnStr _content) {{
    (void)_ctx;
    MnRes_uint8_t_MnStr _r = {{0}};
    char* _pbuf = (char*)malloc((size_t)_path.len + 1);
    if (!_pbuf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    if (_path.len > 0) memcpy(_pbuf, _path.data, (size_t)_path.len);
    _pbuf[_path.len] = '\0';
    FILE* _f = fopen(_pbuf, "wb");
    free(_pbuf);
    if (!_f) {{
        _r.is_err = true;
        _r.val.err = mn_str_lit("failed to open file for writing", 31);
        return _r;
    }}
    if (_content.len > 0 && _content.data != NULL) {{
        size_t _wrote = fwrite(_content.data, 1, (size_t)_content.len, _f);
        if ((int64_t)_wrote != _content.len) {{
            fclose(_f);
            _r.is_err = true;
            _r.val.err = mn_str_lit("short write to file", 19);
            return _r;
        }}
    }}
    fclose(_f);
    _r.is_err = false;
    _r.val.ok = 0;
    return _r;
}}
"#
            );
        }

        if self.results.contains_key("int64_t_MnStr") {
            let _ = writeln!(
                self.out,
                r#"static inline MnRes_int64_t_MnStr mn_int_parse(MnStr _s) {{
    MnRes_int64_t_MnStr _r = {{0}};
    MnStr _t = mn_str_trim(_s);
    if (_t.len == 0) {{
        mn_drop_MnStr(_t);
        _r.is_err = true;
        _r.val.err = mn_str_lit("empty integer string", 20);
        return _r;
    }}
    char* _buf = (char*)malloc((size_t)_t.len + 1);
    if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    memcpy(_buf, _t.data, (size_t)_t.len);
    _buf[_t.len] = '\0';
    mn_drop_MnStr(_t);
    char* _end = NULL;
    errno = 0;
    long long _val = strtoll(_buf, &_end, 10);
    bool _ok = (errno == 0 && _end != _buf && *_end == '\0');
    free(_buf);
    if (!_ok) {{
        _r.is_err = true;
        _r.val.err = mn_str_lit("invalid integer", 15);
        return _r;
    }}
    _r.is_err = false;
    _r.val.ok = (int64_t)_val;
    return _r;
}}
"#
            );
        }

        if self.results.contains_key("int32_t_MnStr") {
            let _ = writeln!(
                self.out,
                r#"static inline MnRes_int32_t_MnStr mn_int32_parse(MnStr _s) {{
    MnRes_int32_t_MnStr _r = {{0}};
    MnStr _t = mn_str_trim(_s);
    if (_t.len == 0) {{
        mn_drop_MnStr(_t);
        _r.is_err = true;
        _r.val.err = mn_str_lit("empty int32 string", 18);
        return _r;
    }}
    char* _buf = (char*)malloc((size_t)_t.len + 1);
    if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    memcpy(_buf, _t.data, (size_t)_t.len);
    _buf[_t.len] = '\0';
    mn_drop_MnStr(_t);
    char* _end = NULL;
    errno = 0;
    long long _val = strtoll(_buf, &_end, 10);
    bool _ok = (errno == 0 && _end != _buf && *_end == '\0' && _val >= INT32_MIN && _val <= INT32_MAX);
    free(_buf);
    if (!_ok) {{
        _r.is_err = true;
        _r.val.err = mn_str_lit("invalid int32", 13);
        return _r;
    }}
    _r.is_err = false;
    _r.val.ok = (int32_t)_val;
    return _r;
}}
"#
            );
        }

        if self.has_net {
            self.emit_net_helpers();
        }
    }

    fn emit_net_helpers(&mut self) {
        let _ = writeln!(
            self.out,
            r#"static inline MnRes_MnStr_MnStr _mn_net_http_request(MnCtx* _ctx, MnStr _url, bool _is_post, MnStr _body) {{
    MnRes_MnStr_MnStr _r = {{0}};
    if (_ctx != NULL) {{
        for (int _i = _ctx->net_mock_count - 1; _i >= 0; _i--) {{
            if (mn_str_eq(_ctx->net_mock_urls[_i], _url)) {{
                _r.is_err = false;
                _r.val.ok = mn_retain_MnStr(_ctx->net_mock_resps[_i]);
                return _r;
            }}
        }}
    }}
    if (_url.len < 7 || memcmp(_url.data, "http://", 7) != 0) {{
        _r.is_err = true;
        _r.val.err = mn_str_lit("unsupported or invalid URL (expected http://)", 45);
        return _r;
    }}
    const char* _rest = _url.data + 7;
    int64_t _rlen = _url.len - 7;
    int64_t _slash = 0;
    while (_slash < _rlen && _rest[_slash] != '/') _slash++;
    int64_t _hostport_len = _slash;
    int64_t _colon = 0;
    while (_colon < _hostport_len && _rest[_colon] != ':') _colon++;
    if (_colon == 0) {{
        _r.is_err = true;
        _r.val.err = mn_str_lit("missing host in URL", 19);
        return _r;
    }}
    char* _host = (char*)malloc((size_t)_colon + 1);
    if (!_host) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    memcpy(_host, _rest, (size_t)_colon);
    _host[_colon] = '\0';
    char _port[16];
    if (_colon < _hostport_len) {{
        int64_t _plen = _hostport_len - _colon - 1;
        if (_plen <= 0 || _plen >= 15) {{
            free(_host);
            _r.is_err = true;
            _r.val.err = mn_str_lit("invalid port in URL", 19);
            return _r;
        }}
        memcpy(_port, _rest + _colon + 1, (size_t)_plen);
        _port[_plen] = '\0';
    }} else {{
        memcpy(_port, "80", 3);
    }}
    int64_t _path_len = _rlen - _slash;
    char* _path = (char*)malloc((size_t)(_path_len > 0 ? _path_len : 1) + 1);
    if (!_path) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    if (_path_len > 0) {{
        memcpy(_path, _rest + _slash, (size_t)_path_len);
        _path[_path_len] = '\0';
    }} else {{
        _path[0] = '/';
        _path[1] = '\0';
        _path_len = 1;
    }}
    char* _host_hdr = (char*)malloc((size_t)_hostport_len + 1);
    if (!_host_hdr) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    memcpy(_host_hdr, _rest, (size_t)_hostport_len);
    _host_hdr[_hostport_len] = '\0';

    struct addrinfo _hints;
    memset(&_hints, 0, sizeof(_hints));
    _hints.ai_family = AF_UNSPEC;
    _hints.ai_socktype = SOCK_STREAM;
    struct addrinfo* _res = NULL;
    if (getaddrinfo(_host, _port, &_hints, &_res) != 0) {{
        free(_host);
        free(_path);
        free(_host_hdr);
        _r.is_err = true;
        _r.val.err = mn_str_lit("DNS resolution failed", 21);
        return _r;
    }}
    int _fd = -1;
    for (struct addrinfo* _p = _res; _p != NULL; _p = _p->ai_next) {{
        _fd = socket(_p->ai_family, _p->ai_socktype, _p->ai_protocol);
        if (_fd < 0) continue;
        if (connect(_fd, _p->ai_addr, _p->ai_addrlen) == 0) break;
        close(_fd);
        _fd = -1;
    }}
    freeaddrinfo(_res);
    free(_host);
    if (_fd < 0) {{
        free(_path);
        free(_host_hdr);
        _r.is_err = true;
        _r.val.err = mn_str_lit("TCP connection failed", 21);
        return _r;
    }}

    size_t _hdr_cap = (size_t)_path_len + (size_t)_hostport_len + 256;
    char* _hdr = (char*)malloc(_hdr_cap);
    if (!_hdr) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    int _hlen = 0;
    if (_is_post) {{
        _hlen = snprintf(_hdr, _hdr_cap,
            "POST %s HTTP/1.1\r\nHost: %s\r\nContent-Type: application/json\r\nContent-Length: %lld\r\nConnection: close\r\n\r\n",
            _path, _host_hdr, (long long)_body.len);
    }} else {{
        _hlen = snprintf(_hdr, _hdr_cap,
            "GET %s HTTP/1.1\r\nHost: %s\r\nConnection: close\r\n\r\n",
            _path, _host_hdr);
    }}
    free(_path);
    free(_host_hdr);

    size_t _sent = 0;
    while (_sent < (size_t)_hlen) {{
        ssize_t _w = send(_fd, _hdr + _sent, (size_t)_hlen - _sent, 0);
        if (_w <= 0) {{
            free(_hdr);
            close(_fd);
            _r.is_err = true;
            _r.val.err = mn_str_lit("HTTP send failed", 16);
            return _r;
        }}
        _sent += (size_t)_w;
    }}
    free(_hdr);

    if (_is_post && _body.len > 0) {{
        size_t _bsent = 0;
        while (_bsent < (size_t)_body.len) {{
            ssize_t _w = send(_fd, _body.data + _bsent, (size_t)_body.len - _bsent, 0);
            if (_w <= 0) {{
                close(_fd);
                _r.is_err = true;
                _r.val.err = mn_str_lit("HTTP body send failed", 21);
                return _r;
            }}
            _bsent += (size_t)_w;
        }}
    }}

    size_t _rcap = 4096;
    size_t _rlen_total = 0;
    char* _rbuf = (char*)malloc(_rcap);
    if (!_rbuf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    for (;;) {{
        if (_rlen_total + 1024 >= _rcap) {{
            _rcap *= 2;
            char* _nrbuf = (char*)realloc(_rbuf, _rcap);
            if (!_nrbuf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
            _rbuf = _nrbuf;
        }}
        ssize_t _nr = recv(_fd, _rbuf + _rlen_total, _rcap - _rlen_total - 1, 0);
        if (_nr < 0) {{
            free(_rbuf);
            close(_fd);
            _r.is_err = true;
            _r.val.err = mn_str_lit("HTTP recv failed", 16);
            return _r;
        }}
        if (_nr == 0) break;
        _rlen_total += (size_t)_nr;
    }}
    close(_fd);
    _rbuf[_rlen_total] = '\0';

    size_t _body_off = 0;
    bool _found_sep = false;
    for (size_t _i = 0; _i + 3 < _rlen_total; _i++) {{
        if (_rbuf[_i] == '\r' && _rbuf[_i+1] == '\n' && _rbuf[_i+2] == '\r' && _rbuf[_i+3] == '\n') {{
            _body_off = _i + 4;
            _found_sep = true;
            break;
        }}
    }}
    if (!_found_sep) {{
        for (size_t _i = 0; _i + 1 < _rlen_total; _i++) {{
            if (_rbuf[_i] == '\n' && _rbuf[_i+1] == '\n') {{
                _body_off = _i + 2;
                _found_sep = true;
                break;
            }}
        }}
    }}
    MnStr _out = _found_sep
        ? mn_str_new_copy(_rbuf + _body_off, (int64_t)(_rlen_total - _body_off))
        : mn_str_new_copy(_rbuf, (int64_t)_rlen_total);
    free(_rbuf);
    _r.is_err = false;
    _r.val.ok = _out;
    return _r;
}}

static inline MnRes_MnStr_MnStr mn_net_http_get(MnCtx* _ctx, MnStr _url) {{
    return _mn_net_http_request(_ctx, _url, false, mn_str_lit("", 0));
}}

static inline MnRes_MnStr_MnStr mn_net_http_post(MnCtx* _ctx, MnStr _url, MnStr _body) {{
    return _mn_net_http_request(_ctx, _url, true, _body);
}}
"#
        );
    }

    fn emit_json_helpers(&mut self) {
        if !self.has_json && self.json_types.is_empty() {
            return;
        }
        self.out.push_str(
            r#"typedef struct {
    char* data;
    int64_t len;
    int64_t cap;
} _MnJBuf;

static inline void _mn_jbuf_init(_MnJBuf* _b) {
    _b->cap = 64;
    _b->len = 0;
    _b->data = (char*)malloc((size_t)_b->cap);
    if (!_b->data) { fprintf(stderr, "out of memory\n"); exit(1); }
}

static inline void _mn_jbuf_grow(_MnJBuf* _b, int64_t _need) {
    if (_b->len + _need >= _b->cap) {
        while (_b->len + _need >= _b->cap) _b->cap *= 2;
        char* _ndata = (char*)realloc(_b->data, (size_t)_b->cap);
        if (!_ndata) { fprintf(stderr, "out of memory\n"); exit(1); }
        _b->data = _ndata;
    }
}

static inline void _mn_jbuf_push_c(_MnJBuf* _b, char _c) {
    _mn_jbuf_grow(_b, 1);
    _b->data[_b->len++] = _c;
}

static inline void _mn_jbuf_push_raw(_MnJBuf* _b, const char* _s, int64_t _n) {
    if (_n <= 0) return;
    _mn_jbuf_grow(_b, _n);
    memcpy(_b->data + _b->len, _s, (size_t)_n);
    _b->len += _n;
}

static inline void _mn_jbuf_push_json_str(_MnJBuf* _b, MnStr _s) {
    _mn_jbuf_push_c(_b, '"');
    for (int64_t _i = 0; _i < _s.len; _i++) {
        unsigned char _c = (unsigned char)_s.data[_i];
        switch (_c) {
            case '"': _mn_jbuf_push_raw(_b, "\\\"", 2); break;
            case '\\': _mn_jbuf_push_raw(_b, "\\\\", 2); break;
            case '\n': _mn_jbuf_push_raw(_b, "\\n", 2); break;
            case '\r': _mn_jbuf_push_raw(_b, "\\r", 2); break;
            case '\t': _mn_jbuf_push_raw(_b, "\\t", 2); break;
            case '\b': _mn_jbuf_push_raw(_b, "\\b", 2); break;
            case '\f': _mn_jbuf_push_raw(_b, "\\f", 2); break;
            default:
                if (_c < 0x20) {
                    char _esc[8];
                    int _n = snprintf(_esc, sizeof(_esc), "\\u%04x", (unsigned)_c);
                    _mn_jbuf_push_raw(_b, _esc, (int64_t)_n);
                } else {
                    _mn_jbuf_push_c(_b, (char)_c);
                }
                break;
        }
    }
    _mn_jbuf_push_c(_b, '"');
}

static inline MnStr _mn_jbuf_finish(_MnJBuf* _b) {
    MnStr _s = mn_str_new_copy(_b->data, _b->len);
    free(_b->data);
    _b->data = NULL;
    return _s;
}

typedef struct {
    const char* p;
    const char* end;
} _MnJCur;

static inline void _mn_j_ws(_MnJCur* _c) {
    while (_c->p < _c->end) {
        char _ch = *_c->p;
        if (_ch == ' ' || _ch == '\t' || _ch == '\n' || _ch == '\r') {
            _c->p++;
        } else {
            break;
        }
    }
}

static inline int _mn_j_hex(char _ch) {
    if (_ch >= '0' && _ch <= '9') return _ch - '0';
    if (_ch >= 'a' && _ch <= 'f') return _ch - 'a' + 10;
    if (_ch >= 'A' && _ch <= 'F') return _ch - 'A' + 10;
    return -1;
}

static inline bool _mn_j_parse_str(_MnJCur* _c, MnStr* _out, MnStr* _err) {
    _mn_j_ws(_c);
    if (_c->p >= _c->end || *_c->p != '"') {
        *_err = mn_str_lit("expected JSON string", 20);
        return false;
    }
    _c->p++;
    _MnJBuf _b;
    _mn_jbuf_init(&_b);
    while (_c->p < _c->end) {
        char _ch = *_c->p++;
        if (_ch == '"') {
            *_out = _mn_jbuf_finish(&_b);
            return true;
        }
        if (_ch == '\\') {
            if (_c->p >= _c->end) {
                free(_b.data);
                *_err = mn_str_lit("unterminated JSON escape", 24);
                return false;
            }
            char _esc = *_c->p++;
            switch (_esc) {
                case '"': _mn_jbuf_push_c(&_b, '"'); break;
                case '\\': _mn_jbuf_push_c(&_b, '\\'); break;
                case '/': _mn_jbuf_push_c(&_b, '/'); break;
                case 'b': _mn_jbuf_push_c(&_b, '\b'); break;
                case 'f': _mn_jbuf_push_c(&_b, '\f'); break;
                case 'n': _mn_jbuf_push_c(&_b, '\n'); break;
                case 'r': _mn_jbuf_push_c(&_b, '\r'); break;
                case 't': _mn_jbuf_push_c(&_b, '\t'); break;
                case 'u': {
                    if (_c->p + 4 > _c->end) {
                        free(_b.data);
                        *_err = mn_str_lit("invalid \\u escape", 17);
                        return false;
                    }
                    uint32_t _cp = 0;
                    for (int _k = 0; _k < 4; _k++) {
                        int _d = _mn_j_hex(_c->p[_k]);
                        if (_d < 0) {
                            free(_b.data);
                            *_err = mn_str_lit("invalid \\u hex", 14);
                            return false;
                        }
                        _cp = (_cp << 4) | (uint32_t)_d;
                    }
                    _c->p += 4;
                    if (_cp < 0x80) {
                        _mn_jbuf_push_c(&_b, (char)_cp);
                    } else if (_cp < 0x800) {
                        _mn_jbuf_push_c(&_b, (char)(0xC0 | (_cp >> 6)));
                        _mn_jbuf_push_c(&_b, (char)(0x80 | (_cp & 0x3F)));
                    } else {
                        _mn_jbuf_push_c(&_b, (char)(0xE0 | (_cp >> 12)));
                        _mn_jbuf_push_c(&_b, (char)(0x80 | ((_cp >> 6) & 0x3F)));
                        _mn_jbuf_push_c(&_b, (char)(0x80 | (_cp & 0x3F)));
                    }
                    break;
                }
                default:
                    free(_b.data);
                    *_err = mn_str_lit("invalid JSON escape", 19);
                    return false;
            }
        } else {
            _mn_jbuf_push_c(&_b, _ch);
        }
    }
    free(_b.data);
    *_err = mn_str_lit("unterminated JSON string", 24);
    return false;
}

static inline bool _mn_j_parse_int(_MnJCur* _c, int64_t* _out, MnStr* _err) {
    _mn_j_ws(_c);
    if (_c->p >= _c->end) {
        *_err = mn_str_lit("expected JSON integer", 21);
        return false;
    }
    const char* _s = _c->p;
    if (*_s == '-') _s++;
    if (_s >= _c->end || *_s < '0' || *_s > '9') {
        *_err = mn_str_lit("expected JSON integer", 21);
        return false;
    }
    while (_s < _c->end && *_s >= '0' && *_s <= '9') _s++;
    if (_s < _c->end && (*_s == '.' || *_s == 'e' || *_s == 'E')) {
        *_err = mn_str_lit("expected integer, got float", 27);
        return false;
    }
    size_t _n = (size_t)(_s - _c->p);
    char* _buf = (char*)malloc(_n + 1);
    if (!_buf) { fprintf(stderr, "out of memory\n"); exit(1); }
    memcpy(_buf, _c->p, _n);
    _buf[_n] = '\0';
    char* _endp = NULL;
    errno = 0;
    long long _v = strtoll(_buf, &_endp, 10);
    bool _ok = (errno == 0 && _endp == _buf + _n);
    free(_buf);
    if (!_ok) {
        *_err = mn_str_lit("invalid JSON integer", 20);
        return false;
    }
    _c->p = _s;
    *_out = (int64_t)_v;
    return true;
}

static inline bool _mn_j_parse_float(_MnJCur* _c, double* _out, MnStr* _err) {
    _mn_j_ws(_c);
    if (_c->p >= _c->end) {
        *_err = mn_str_lit("expected JSON number", 20);
        return false;
    }
    const char* _s = _c->p;
    if (*_s == '-') _s++;
    if (_s >= _c->end || *_s < '0' || *_s > '9') {
        *_err = mn_str_lit("expected JSON number", 20);
        return false;
    }
    while (_s < _c->end && *_s >= '0' && *_s <= '9') _s++;
    if (_s < _c->end && *_s == '.') {
        _s++;
        if (_s >= _c->end || *_s < '0' || *_s > '9') {
            *_err = mn_str_lit("invalid JSON float", 18);
            return false;
        }
        while (_s < _c->end && *_s >= '0' && *_s <= '9') _s++;
    }
    if (_s < _c->end && (*_s == 'e' || *_s == 'E')) {
        _s++;
        if (_s < _c->end && (*_s == '+' || *_s == '-')) _s++;
        if (_s >= _c->end || *_s < '0' || *_s > '9') {
            *_err = mn_str_lit("invalid JSON exponent", 21);
            return false;
        }
        while (_s < _c->end && *_s >= '0' && *_s <= '9') _s++;
    }
    size_t _n = (size_t)(_s - _c->p);
    char* _buf = (char*)malloc(_n + 1);
    if (!_buf) { fprintf(stderr, "out of memory\n"); exit(1); }
    memcpy(_buf, _c->p, _n);
    _buf[_n] = '\0';
    char* _endp = NULL;
    double _v = strtod(_buf, &_endp);
    bool _ok = (_endp == _buf + _n);
    free(_buf);
    if (!_ok) {
        *_err = mn_str_lit("invalid JSON float", 18);
        return false;
    }
    _c->p = _s;
    *_out = _v;
    return true;
}

static inline bool _mn_j_parse_bool(_MnJCur* _c, bool* _out, MnStr* _err) {
    _mn_j_ws(_c);
    if (_c->p + 4 <= _c->end && memcmp(_c->p, "true", 4) == 0) {
        _c->p += 4;
        *_out = true;
        return true;
    }
    if (_c->p + 5 <= _c->end && memcmp(_c->p, "false", 5) == 0) {
        _c->p += 5;
        *_out = false;
        return true;
    }
    *_err = mn_str_lit("expected JSON boolean", 21);
    return false;
}

static inline bool _mn_j_parse_null(_MnJCur* _c) {
    _mn_j_ws(_c);
    if (_c->p + 4 <= _c->end && memcmp(_c->p, "null", 4) == 0) {
        _c->p += 4;
        return true;
    }
    return false;
}

static inline bool _mn_j_skip_value(_MnJCur* _c, MnStr* _err) {
    _mn_j_ws(_c);
    if (_c->p >= _c->end) {
        *_err = mn_str_lit("unexpected end of JSON", 22);
        return false;
    }
    char _ch = *_c->p;
    if (_ch == '"') {
        MnStr _tmp = {0};
        if (!_mn_j_parse_str(_c, &_tmp, _err)) return false;
        mn_drop_MnStr(_tmp);
        return true;
    }
    if (_ch == '{') {
        _c->p++;
        _mn_j_ws(_c);
        if (_c->p < _c->end && *_c->p == '}') { _c->p++; return true; }
        for (;;) {
            MnStr _k = {0};
            if (!_mn_j_parse_str(_c, &_k, _err)) return false;
            mn_drop_MnStr(_k);
            _mn_j_ws(_c);
            if (_c->p >= _c->end || *_c->p != ':') {
                *_err = mn_str_lit("expected ':' in JSON object", 27);
                return false;
            }
            _c->p++;
            if (!_mn_j_skip_value(_c, _err)) return false;
            _mn_j_ws(_c);
            if (_c->p < _c->end && *_c->p == ',') { _c->p++; continue; }
            if (_c->p < _c->end && *_c->p == '}') { _c->p++; return true; }
            *_err = mn_str_lit("expected ',' or '}' in JSON object", 34);
            return false;
        }
    }
    if (_ch == '[') {
        _c->p++;
        _mn_j_ws(_c);
        if (_c->p < _c->end && *_c->p == ']') { _c->p++; return true; }
        for (;;) {
            if (!_mn_j_skip_value(_c, _err)) return false;
            _mn_j_ws(_c);
            if (_c->p < _c->end && *_c->p == ',') { _c->p++; continue; }
            if (_c->p < _c->end && *_c->p == ']') { _c->p++; return true; }
            *_err = mn_str_lit("expected ',' or ']' in JSON array", 33);
            return false;
        }
    }
    if (_ch == 't' || _ch == 'f') {
        bool _b = false;
        return _mn_j_parse_bool(_c, &_b, _err);
    }
    if (_ch == 'n') {
        if (_mn_j_parse_null(_c)) return true;
        *_err = mn_str_lit("invalid JSON literal", 20);
        return false;
    }
    double _d = 0.0;
    return _mn_j_parse_float(_c, &_d, _err);
}

"#,
        );

        let jtypes: Vec<(String, Type)> = self
            .json_types
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();

        // Forward declare encode & decode_inner for recursive/nested JSON types
        for (jid, ty) in &jtypes {
            let ct = self.c_type(ty);
            let _ = writeln!(
                self.out,
                "static inline void _mn_json_encode_buf_{jid}(_MnJBuf* _b, {ct} _v);"
            );
            let _ = writeln!(
                self.out,
                "static inline bool _mn_json_decode_inner_{jid}(_MnJCur* _c, {ct}* _out, MnStr* _err);"
            );
        }
        self.out.push('\n');

        for (jid, ty) in jtypes {
            self.emit_single_json_codec(&jid, &ty);
        }
    }

    fn emit_single_json_codec(&mut self, jid: &str, ty: &Type) {
        let ct = self.c_type(ty);
        let canon = self.canonical_type(ty);
        let res_c = self.c_type(&Type::Result(Box::new(canon.clone()), Box::new(Type::Str)));

        // Encoder
        let _ = writeln!(
            self.out,
            "static inline void _mn_json_encode_buf_{jid}(_MnJBuf* _b, {ct} _v) {{"
        );
        match ty {
            Type::Int => {
                let _ = writeln!(
                    self.out,
                    "    char _tmp[32]; int _n = snprintf(_tmp, sizeof(_tmp), \"%lld\", (long long)_v); _mn_jbuf_push_raw(_b, _tmp, (int64_t)_n);"
                );
            }
            Type::Int32 => {
                let _ = writeln!(
                    self.out,
                    "    char _tmp[24]; int _n = snprintf(_tmp, sizeof(_tmp), \"%d\", (int)_v); _mn_jbuf_push_raw(_b, _tmp, (int64_t)_n);"
                );
            }
            Type::Byte => {
                let _ = writeln!(
                    self.out,
                    "    char _tmp[16]; int _n = snprintf(_tmp, sizeof(_tmp), \"%u\", (unsigned)_v); _mn_jbuf_push_raw(_b, _tmp, (int64_t)_n);"
                );
            }
            Type::Float => {
                let _ = writeln!(
                    self.out,
                    "    char _tmp[64]; int _n = snprintf(_tmp, sizeof(_tmp), \"%.17g\", _v); _mn_jbuf_push_raw(_b, _tmp, (int64_t)_n);"
                );
            }
            Type::Bool => {
                let _ = writeln!(
                    self.out,
                    "    if (_v) _mn_jbuf_push_raw(_b, \"true\", 4); else _mn_jbuf_push_raw(_b, \"false\", 5);"
                );
            }
            Type::Str => {
                let _ = writeln!(self.out, "    _mn_jbuf_push_json_str(_b, _v);");
            }
            Type::Distinct(name) => {
                if let Some(info) = self.checked.type_aliases.get(name).cloned() {
                    let base_jid = self.json_type_id(&info.base);
                    let _ = writeln!(self.out, "    _mn_json_encode_buf_{base_jid}(_b, _v);");
                } else {
                    let _ = writeln!(self.out, "    (void)_v; _mn_jbuf_push_raw(_b, \"null\", 4);");
                }
            }
            Type::Option(inner) => {
                let iid = self.json_type_id(inner);
                let _ = writeln!(
                    self.out,
                    "    if (_v.is_some) {{ _mn_json_encode_buf_{iid}(_b, _v.val); }} else {{ _mn_jbuf_push_raw(_b, \"null\", 4); }}"
                );
            }
            Type::List(inner) => {
                let iid = self.json_type_id(inner);
                let _ = writeln!(
                    self.out,
                    "    _mn_jbuf_push_c(_b, '[');\n    for (int64_t _i = 0; _i < _v.len; _i++) {{\n        if (_i > 0) _mn_jbuf_push_c(_b, ',');\n        _mn_json_encode_buf_{iid}(_b, _v.data[_i]);\n    }}\n    _mn_jbuf_push_c(_b, ']');"
                );
            }
            Type::Struct(name) | Type::GenericStruct(name, _) => {
                let fields = self.raw_struct_fields(ty, name);
                let _ = writeln!(self.out, "    _mn_jbuf_push_c(_b, '{{');");
                if fields.is_empty() {
                    let _ = writeln!(self.out, "    (void)_v;");
                }
                for (idx, (fname, fty)) in fields.iter().enumerate() {
                    let fjid = self.json_type_id(fty);
                    let sf = sanitize_ident(fname);
                    if idx > 0 {
                        let _ = writeln!(self.out, "    _mn_jbuf_push_c(_b, ',');");
                    }
                    let key_lit = c_raw_str_lit(&format!("\"{}\":", fname));
                    let _ = writeln!(
                        self.out,
                        "    _mn_jbuf_push_raw(_b, {key_lit}, {});",
                        fname.len() + 3
                    );
                    let _ = writeln!(
                        self.out,
                        "    _mn_json_encode_buf_{fjid}(_b, _v.mn_f_{sf});"
                    );
                }
                let _ = writeln!(self.out, "    _mn_jbuf_push_c(_b, '}}');");
            }
            _ => {
                let _ = writeln!(self.out, "    (void)_v; _mn_jbuf_push_raw(_b, \"null\", 4);");
            }
        }
        let _ = writeln!(self.out, "}}\n");

        let _ = writeln!(
            self.out,
            "static inline MnStr mn_json_encode_{jid}({ct} _v) {{\n    _MnJBuf _b;\n    _mn_jbuf_init(&_b);\n    _mn_json_encode_buf_{jid}(&_b, _v);\n    return _mn_jbuf_finish(&_b);\n}}\n"
        );

        // Decoder inner
        let _ = writeln!(
            self.out,
            "static inline bool _mn_json_decode_inner_{jid}(_MnJCur* _c, {ct}* _out, MnStr* _err) {{"
        );
        match ty {
            Type::Int => {
                let _ = writeln!(self.out, "    return _mn_j_parse_int(_c, _out, _err);");
            }
            Type::Int32 => {
                let _ = writeln!(
                    self.out,
                    "    int64_t _v = 0;\n    if (!_mn_j_parse_int(_c, &_v, _err)) return false;\n    if (_v < INT32_MIN || _v > INT32_MAX) {{ *_err = mn_str_lit(\"int32 out of range\", 18); return false; }}\n    *_out = (int32_t)_v;\n    return true;"
                );
            }
            Type::Byte => {
                let _ = writeln!(
                    self.out,
                    "    int64_t _v = 0;\n    if (!_mn_j_parse_int(_c, &_v, _err)) return false;\n    if (_v < 0 || _v > 255) {{ *_err = mn_str_lit(\"byte out of range\", 17); return false; }}\n    *_out = (uint8_t)_v;\n    return true;"
                );
            }
            Type::Float => {
                let _ = writeln!(self.out, "    return _mn_j_parse_float(_c, _out, _err);");
            }
            Type::Bool => {
                let _ = writeln!(self.out, "    return _mn_j_parse_bool(_c, _out, _err);");
            }
            Type::Str => {
                let _ = writeln!(self.out, "    return _mn_j_parse_str(_c, _out, _err);");
            }
            Type::Distinct(name) => {
                if let Some(info) = self.checked.type_aliases.get(name).cloned() {
                    let base_jid = self.json_type_id(&info.base);
                    let base_c = self.c_type(&info.base);
                    let base_zero = self.zero_init(&info.base);
                    let _ = writeln!(
                        self.out,
                        "    {base_c} _tmp = {base_zero};\n    if (!_mn_json_decode_inner_{base_jid}(_c, &_tmp, _err)) return false;"
                    );
                    if info.refinement.is_some() {
                        let sname = sanitize_ident(name);
                        let res_t = format!("MnRes_{}_Str", sname);
                        let drop_tmp = self.drop_stmt(&info.base, "_tmp").unwrap_or_default();
                        let _ = writeln!(
                            self.out,
                            "    {res_t} _pr = mn_parse_{sname}(_tmp);\n    {drop_tmp}\n    if (_pr.is_err) {{ *_err = _pr.val.err; return false; }}\n    *_out = _pr.val.ok;\n    return true;"
                        );
                    } else {
                        let _ = writeln!(self.out, "    *_out = _tmp;\n    return true;");
                    }
                } else {
                    let _ = writeln!(
                        self.out,
                        "    (void)_c; (void)_out; *_err = mn_str_lit(\"unknown distinct type\", 21); return false;"
                    );
                }
            }
            Type::Option(inner) => {
                let iid = self.json_type_id(inner);
                let _ = writeln!(
                    self.out,
                    "    if (_mn_j_parse_null(_c)) {{\n        _out->is_some = false;\n        return true;\n    }}\n    if (!_mn_json_decode_inner_{iid}(_c, &_out->val, _err)) return false;\n    _out->is_some = true;\n    return true;"
                );
            }
            Type::List(inner) => {
                let iid = self.json_type_id(inner);
                let ict = self.c_type(inner);
                let icid = self.c_type_id(inner);
                let izero = self.zero_init(inner);
                let _ = writeln!(
                    self.out,
                    r#"    _mn_j_ws(_c);
    if (_c->p >= _c->end || *_c->p != '[') {{
        *_err = mn_str_lit("expected JSON array", 19);
        return false;
    }}
    _c->p++;
    MnList_{icid} _list = mn_list_{icid}_new();
    _mn_j_ws(_c);
    if (_c->p < _c->end && *_c->p == ']') {{
        _c->p++;
        *_out = _list;
        return true;
    }}
    for (;;) {{
        {ict} _elem = {izero};
        if (!_mn_json_decode_inner_{iid}(_c, &_elem, _err)) {{
            mn_drop_MnList_{icid}(_list);
            return false;
        }}
        if (_list.len >= _list.cap) {{
            int64_t _ncap = (_list.cap == 0) ? 8 : (_list.cap * 2);
            {ict}* _ndata = ({ict}*)realloc(_list.data, (size_t)_ncap * sizeof({ict}));
            if (!_ndata) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
            _list.data = _ndata;
            _list.cap = _ncap;
        }}
        _list.data[_list.len++] = _elem;
        _mn_j_ws(_c);
        if (_c->p < _c->end && *_c->p == ',') {{ _c->p++; continue; }}
        if (_c->p < _c->end && *_c->p == ']') {{ _c->p++; *_out = _list; return true; }}
        mn_drop_MnList_{icid}(_list);
        *_err = mn_str_lit("expected ',' or ']' in JSON array", 33);
        return false;
    }}"#
                );
            }
            Type::Struct(name) | Type::GenericStruct(name, _) => {
                let fields = self.raw_struct_fields(ty, name);
                let scid = self.c_type_id(&canon);
                let drop_struct = self.drop_stmt(&canon, "_s").unwrap_or_default();
                let _ = writeln!(
                    self.out,
                    r#"    _mn_j_ws(_c);
    if (_c->p >= _c->end || *_c->p != '{{') {{
        *_err = mn_str_lit("expected JSON object", 20);
        return false;
    }}
    _c->p++;
    {scid} _s = {{0}};"#
                );
                for (fname, _) in &fields {
                    let sf = sanitize_ident(fname);
                    let _ = writeln!(self.out, "    bool _seen_{sf} = false;");
                }
                let _ = writeln!(
                    self.out,
                    r#"    _mn_j_ws(_c);
    if (_c->p >= _c->end || *_c->p != '}}') {{
        for (;;) {{
            MnStr _key = {{0}};
            if (!_mn_j_parse_str(_c, &_key, _err)) {{
                {drop_struct}
                return false;
            }}
            _mn_j_ws(_c);
            if (_c->p >= _c->end || *_c->p != ':') {{
                mn_drop_MnStr(_key);
                {drop_struct}
                *_err = mn_str_lit("expected ':' in JSON object", 27);
                return false;
            }}
            _c->p++;"#
                );
                if fields.is_empty() {
                    let _ = writeln!(
                        self.out,
                        "            mn_drop_MnStr(_key);\n            if (!_mn_j_skip_value(_c, _err)) {{ {drop_struct} return false; }}"
                    );
                } else {
                    for (idx, (fname, fty)) in fields.iter().enumerate() {
                        let sf = sanitize_ident(fname);
                        let fjid = self.json_type_id(fty);
                        let kw = if idx == 0 { "if" } else { "} else if" };
                        let key_lit = c_str_lit(fname);
                        let drop_prev = self
                            .drop_stmt(fty, &format!("_s.mn_f_{sf}"))
                            .unwrap_or_default();
                        let fzero = self.zero_init(fty);
                        let _ = writeln!(
                            self.out,
                            "            {kw} (mn_str_eq(_key, {key_lit})) {{\n                mn_drop_MnStr(_key);\n                if (_seen_{sf}) {{ {drop_prev} _s.mn_f_{sf} = ({}){fzero}; }}\n                if (!_mn_json_decode_inner_{fjid}(_c, &_s.mn_f_{sf}, _err)) {{ {drop_struct} return false; }}\n                _seen_{sf} = true;",
                            self.c_type(fty)
                        );
                    }
                    let _ = writeln!(
                        self.out,
                        "            }} else {{\n                mn_drop_MnStr(_key);\n                if (!_mn_j_skip_value(_c, _err)) {{ {drop_struct} return false; }}\n            }}"
                    );
                }
                let _ = writeln!(
                    self.out,
                    r#"            _mn_j_ws(_c);
            if (_c->p < _c->end && *_c->p == ',') {{ _c->p++; continue; }}
            if (_c->p < _c->end && *_c->p == '}}') {{ _c->p++; break; }}
            {drop_struct}
            *_err = mn_str_lit("expected ',' or '}}' in JSON object", 34);
            return false;
        }}
    }} else {{
        _c->p++;
    }}"#
                );
                for (fname, fty) in &fields {
                    if !matches!(self.canonical_type(fty), Type::Option(_)) {
                        let sf = sanitize_ident(fname);
                        let msg = c_str_lit(&format!("missing JSON field: {}", fname));
                        let _ = writeln!(
                            self.out,
                            "    if (!_seen_{sf}) {{ {drop_struct} *_err = {msg}; return false; }}"
                        );
                    }
                }
                let _ = writeln!(self.out, "    *_out = _s;\n    return true;");
            }
            _ => {
                let _ = writeln!(
                    self.out,
                    "    (void)_c; (void)_out; *_err = mn_str_lit(\"unsupported JSON type\", 21); return false;"
                );
            }
        }
        let _ = writeln!(self.out, "}}\n");

        let zero_val = self.zero_init(&canon);
        let drop_val = self.drop_stmt(&canon, "_val").unwrap_or_default();
        let _ = writeln!(
            self.out,
            r#"static inline {res_c} mn_json_decode_{jid}(MnStr _raw) {{
    {res_c} _r = {{0}};
    _MnJCur _c = {{ _raw.data, _raw.data + _raw.len }};
    {ct} _val = {zero_val};
    MnStr _err = {{0}};
    if (!_mn_json_decode_inner_{jid}(&_c, &_val, &_err)) {{
        _r.is_err = true;
        _r.val.err = _err;
        return _r;
    }}
    _mn_j_ws(&_c);
    if (_c.p != _c.end) {{
        {drop_val}
        _r.is_err = true;
        _r.val.err = mn_str_lit("trailing JSON characters", 24);
        return _r;
    }}
    _r.is_err = false;
    _r.val.ok = _val;
    return _r;
}}
"#
        );
    }

    fn raw_struct_fields(&self, ty: &Type, name: &str) -> Vec<(String, Type)> {
        if let Some(s) = self.checked.structs.get(name) {
            match ty {
                Type::GenericStruct(_, args) => {
                    let subst: HashMap<String, Type> = s
                        .type_params
                        .iter()
                        .zip(args.iter())
                        .map(|((tp, _), arg)| (tp.clone(), arg.clone()))
                        .collect();
                    s.fields
                        .iter()
                        .map(|(fn_, ft)| (fn_.clone(), Self::subst_type_with(ft, &subst)))
                        .collect()
                }
                _ => s.fields.clone(),
            }
        } else {
            Vec::new()
        }
    }

    fn fn_sig_for_decl(&self, f: &FnDecl, subst: &HashMap<String, Type>) -> FnSig {
        if subst.is_empty() {
            if let Some(sig) = self.checked.functions.get(&f.name) {
                return sig.clone();
            }
        } else if let Some(sig) = self.checked.functions.get(&f.name) {
            return FnSig {
                name: sig.name.clone(),
                type_params: Vec::new(),
                self_mode: sig.self_mode,
                params: sig
                    .params
                    .iter()
                    .map(|(n, t)| (n.clone(), Self::subst_type_with(t, subst)))
                    .collect(),
                ret: Self::subst_type_with(&sig.ret, subst),
                err: sig.err.as_ref().map(|e| Self::subst_type_with(e, subst)),
                uses: sig.uses.clone(),
            };
        }
        FnSig {
            name: f.name.clone(),
            type_params: f
                .type_params
                .iter()
                .map(|tp| (tp.name.clone(), tp.bound.clone()))
                .collect(),
            self_mode: None,
            params: f
                .params
                .iter()
                .map(|p| (p.name.clone(), self.resolve_type_expr_with(&p.ty, subst)))
                .collect(),
            ret: f
                .ret_type
                .as_ref()
                .map(|t| self.resolve_type_expr_with(t, subst))
                .unwrap_or(Type::Unit),
            err: f
                .err_type
                .as_ref()
                .map(|t| self.resolve_type_expr_with(t, subst)),
            uses: f.uses.iter().cloned().collect(),
        }
    }

    fn method_sig_for_decl(
        &self,
        type_name: &str,
        imp: &ImplDecl,
        m: &FnDecl,
        subst: &HashMap<String, Type>,
    ) -> (FnSig, Type) {
        let self_ty = self.resolve_type_expr_with(&imp.target, subst);
        if let Some(sig) = self
            .checked
            .methods
            .get(&(type_name.to_string(), m.name.clone()))
        {
            let non_self: Vec<(String, Type)> = sig
                .params
                .iter()
                .filter(|(n, _)| n != "self")
                .map(|(n, t)| (n.clone(), Self::subst_type_with(t, subst)))
                .collect();
            let self_mode = sig.self_mode.or_else(|| {
                m.params.first().and_then(|p| {
                    if p.name == "self" {
                        Some(if p.is_mut {
                            SelfMode::Mut
                        } else {
                            SelfMode::Borrow
                        })
                    } else {
                        None
                    }
                })
            });
            return (
                FnSig {
                    name: sig.name.clone(),
                    type_params: Vec::new(),
                    self_mode,
                    params: non_self,
                    ret: Self::subst_type_with(&sig.ret, subst),
                    err: sig.err.as_ref().map(|e| Self::subst_type_with(e, subst)),
                    uses: sig.uses.clone(),
                },
                self_ty,
            );
        }

        let self_mode = m.params.first().and_then(|p| {
            if p.name == "self" {
                Some(if p.is_mut {
                    SelfMode::Mut
                } else {
                    SelfMode::Borrow
                })
            } else {
                None
            }
        });
        let non_self: Vec<(String, Type)> = m
            .params
            .iter()
            .filter(|p| p.name != "self")
            .map(|p| (p.name.clone(), self.resolve_type_expr_with(&p.ty, subst)))
            .collect();
        (
            FnSig {
                name: m.name.clone(),
                type_params: Vec::new(),
                self_mode,
                params: non_self,
                ret: m
                    .ret_type
                    .as_ref()
                    .map(|t| self.resolve_type_expr_with(t, subst))
                    .unwrap_or(Type::Unit),
                err: m
                    .err_type
                    .as_ref()
                    .map(|t| self.resolve_type_expr_with(t, subst)),
                uses: m.uses.iter().cloned().collect(),
            },
            self_ty,
        )
    }

    fn fn_c_return_type(&self, sig: &FnSig) -> String {
        match &sig.err {
            Some(err) => self.c_try_type(&sig.ret, err),
            None => self.c_type(&sig.ret),
        }
    }

    fn mono_fn_c_name(&self, name: &str, type_args: &[Type]) -> String {
        if type_args.is_empty() {
            format!("mn_fn_{}", sanitize_ident(name))
        } else {
            let arg_ids: Vec<String> = type_args.iter().map(|a| self.c_type_id(a)).collect();
            format!("mn_fn_{}__{}", sanitize_ident(name), arg_ids.join("_"))
        }
    }

    fn method_c_name(&self, type_name: &str, method_name: &str, type_args: &[Type]) -> String {
        if type_args.is_empty() {
            format!(
                "mn_method_{}_{}",
                sanitize_ident(type_name),
                sanitize_ident(method_name)
            )
        } else {
            let arg_ids: Vec<String> = type_args.iter().map(|a| self.c_type_id(a)).collect();
            format!(
                "mn_method_{}_{}_{}",
                sanitize_ident(type_name),
                arg_ids.join("_"),
                sanitize_ident(method_name)
            )
        }
    }

    fn fn_c_signature(&self, c_name: &str, sig: &FnSig, self_ty: Option<&Type>) -> String {
        let ret_c = self.fn_c_return_type(sig);
        let mut params = Vec::new();
        if !sig.uses.is_empty() {
            params.push("MnCtx* _ctx".to_string());
        }
        if let (Some(mode), Some(sty)) = (sig.self_mode, self_ty) {
            let sc = self.c_type(sty);
            match mode {
                SelfMode::Borrow => params.push(format!("{} _self", sc)),
                SelfMode::Mut => params.push(format!("{}* _self", sc)),
            }
        }
        for (pname, pty) in &sig.params {
            params.push(format!("{} mn_v_{}", self.c_type(pty), sanitize_ident(pname)));
        }
        let param_str = if params.is_empty() {
            "void".to_string()
        } else {
            params.join(", ")
        };
        format!("{} {}({})", ret_c, c_name, param_str)
    }

    fn emit_fn_forward_decls(&mut self) {
        let mut decls = Vec::new();
        let items = self.checked.program.items.clone();

        let mut fn_decls: HashMap<String, FnDecl> = HashMap::new();
        let mut impl_methods: HashMap<(String, String), (ImplDecl, FnDecl)> = HashMap::new();

        for item in &items {
            match item {
                Item::Fn(f) => {
                    fn_decls.insert(f.name.clone(), f.clone());
                    if f.type_params.is_empty() {
                        let sig = self.fn_sig_for_decl(f, &HashMap::new());
                        let cname = self.mono_fn_c_name(&f.name, &[]);
                        decls.push(self.fn_c_signature(&cname, &sig, None));
                    }
                }
                Item::Impl(imp) => {
                    if let Some(tname) = Self::impl_target_name(&imp.target) {
                        for m in &imp.methods {
                            impl_methods.insert(
                                (tname.clone(), m.name.clone()),
                                (imp.clone(), m.clone()),
                            );
                            if imp.type_params.is_empty() && m.type_params.is_empty() {
                                let (sig, sty) =
                                    self.method_sig_for_decl(&tname, imp, m, &HashMap::new());
                                let cname = self.method_c_name(&tname, &m.name, &[]);
                                decls.push(self.fn_c_signature(&cname, &sig, Some(&sty)));
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        let mono_fns: Vec<MonoFnKey> = self.mono_fns.iter().cloned().collect();
        for key in mono_fns {
            if let Some(f) = fn_decls.get(&key.name) {
                let subst: HashMap<String, Type> = f
                    .type_params
                    .iter()
                    .zip(key.args.iter())
                    .map(|(tp, a)| (tp.name.clone(), a.clone()))
                    .collect();
                let sig = self.fn_sig_for_decl(f, &subst);
                let cname = self.mono_fn_c_name(&key.name, &key.args);
                decls.push(self.fn_c_signature(&cname, &sig, None));
            }
        }

        let mono_methods: Vec<MonoMethodKey> = self.mono_methods.iter().cloned().collect();
        for key in mono_methods {
            if let Some((imp, m)) = impl_methods.get(&(key.type_name.clone(), key.method_name.clone())) {
                let mut tp_names: Vec<String> =
                    imp.type_params.iter().map(|tp| tp.name.clone()).collect();
                for tp in &m.type_params {
                    if !tp_names.contains(&tp.name) {
                        tp_names.push(tp.name.clone());
                    }
                }
                let subst: HashMap<String, Type> = tp_names
                    .into_iter()
                    .zip(key.args.iter().cloned())
                    .collect();
                let (sig, sty) = self.method_sig_for_decl(&key.type_name, imp, m, &subst);
                let cname = self.method_c_name(&key.type_name, &key.method_name, &key.args);
                decls.push(self.fn_c_signature(&cname, &sig, Some(&sty)));
            }
        }

        for decl in decls {
            let _ = writeln!(self.out, "{};", decl);
        }
        self.out.push('\n');
    }

    fn emit_all_fn_defs(&mut self) -> String {
        let mut buf = String::new();
        let items = self.checked.program.items.clone();
        let mut fn_decls: HashMap<String, FnDecl> = HashMap::new();
        let mut impl_methods: HashMap<(String, String), (ImplDecl, FnDecl)> = HashMap::new();

        for item in &items {
            match item {
                Item::Fn(f) => {
                    fn_decls.insert(f.name.clone(), f.clone());
                    if f.type_params.is_empty() {
                        let sig = self.fn_sig_for_decl(f, &HashMap::new());
                        let cname = self.mono_fn_c_name(&f.name, &[]);
                        buf.push_str(&self.emit_single_fn_str(
                            &cname,
                            f,
                            sig,
                            None,
                            HashMap::new(),
                        ));
                    }
                }
                Item::Impl(imp) => {
                    if let Some(tname) = Self::impl_target_name(&imp.target) {
                        for m in &imp.methods {
                            impl_methods.insert(
                                (tname.clone(), m.name.clone()),
                                (imp.clone(), m.clone()),
                            );
                            if imp.type_params.is_empty() && m.type_params.is_empty() {
                                let (sig, sty) =
                                    self.method_sig_for_decl(&tname, imp, m, &HashMap::new());
                                let cname = self.method_c_name(&tname, &m.name, &[]);
                                buf.push_str(&self.emit_single_fn_str(
                                    &cname,
                                    m,
                                    sig,
                                    Some(sty),
                                    HashMap::new(),
                                ));
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        let mono_fns: Vec<MonoFnKey> = self.mono_fns.iter().cloned().collect();
        for key in mono_fns {
            if let Some(f) = fn_decls.get(&key.name) {
                let subst: HashMap<String, Type> = f
                    .type_params
                    .iter()
                    .zip(key.args.iter())
                    .map(|(tp, a)| (tp.name.clone(), a.clone()))
                    .collect();
                let sig = self.fn_sig_for_decl(f, &subst);
                let cname = self.mono_fn_c_name(&key.name, &key.args);
                buf.push_str(&self.emit_single_fn_str(&cname, f, sig, None, subst));
            }
        }

        let mono_methods: Vec<MonoMethodKey> = self.mono_methods.iter().cloned().collect();
        for key in mono_methods {
            if let Some((imp, m)) = impl_methods.get(&(key.type_name.clone(), key.method_name.clone())) {
                let mut tp_names: Vec<String> =
                    imp.type_params.iter().map(|tp| tp.name.clone()).collect();
                for tp in &m.type_params {
                    if !tp_names.contains(&tp.name) {
                        tp_names.push(tp.name.clone());
                    }
                }
                let subst: HashMap<String, Type> = tp_names
                    .into_iter()
                    .zip(key.args.iter().cloned())
                    .collect();
                let (sig, sty) = self.method_sig_for_decl(&key.type_name, imp, m, &subst);
                let cname = self.method_c_name(&key.type_name, &key.method_name, &key.args);
                buf.push_str(&self.emit_single_fn_str(
                    &cname,
                    m,
                    sig,
                    Some(sty),
                    subst,
                ));
            }
        }

        if self.test_mode {
            buf.push_str(&self.emit_test_fns_str());
        }
        buf
    }

    fn emit_single_fn_str(
        &mut self,
        c_name: &str,
        f: &FnDecl,
        sig: FnSig,
        self_ty: Option<Type>,
        type_subst: HashMap<String, Type>,
    ) -> String {
        let mut out = String::new();
        let header = self.fn_c_signature(c_name, &sig, self_ty.as_ref());
        let _ = writeln!(out, "{} {{", header);

        let mut fc = FnEmitter::new(
            self,
            sig.clone(),
            !sig.uses.is_empty(),
            f.ensures.clone(),
            type_subst,
        );
        if !sig.uses.is_empty() {
            fc.emit_line("(void)_ctx;");
        }
        if let (Some(mode), Some(sty)) = (sig.self_mode, self_ty) {
            fc.emit_line("(void)_self;");
            let access = match mode {
                SelfMode::Borrow => "_self".to_string(),
                SelfMode::Mut => "(*_self)".to_string(),
            };
            fc.register_param("self", access, sty, false);
        }

        let decl_mut_map: HashMap<&str, bool> =
            f.params.iter().map(|p| (p.name.as_str(), p.is_mut)).collect();

        for (pname, pty) in &sig.params {
            let cvar = format!("mn_v_{}", sanitize_ident(pname));
            fc.emit_line(&format!("(void){};", cvar));
            let is_mut_param = decl_mut_map.get(pname.as_str()).copied().unwrap_or(false);
            if is_mut_param && fc.cg.type_needs_drop(pty) {
                let retained = fc.cg.retain_expr(pty, &cvar);
                fc.emit_line(&format!("{} = {};", cvar, retained));
                fc.register_param(pname, cvar, pty.clone(), true);
            } else {
                fc.register_param(pname, cvar, pty.clone(), false);
            }
        }

        // Check requires contracts
        for req in &f.requires {
            fc.push_temp_frame();
            let cond = fc.emit_expr(req);
            fc.emit_line(&format!(
                "if (!({})) {{ _mn_fail_runtime({}); }}",
                cond,
                c_raw_str_lit(&format!("contract failed: requires in {}", f.name))
            ));
            fc.pop_and_flush_temp_frame(None);
        }

        fc.emit_fn_body(&f.body);
        let body_code = fc.finish();
        out.push_str(&body_code);
        let _ = writeln!(out, "}}\n");
        out
    }

    fn emit_test_fns_str(&mut self) -> String {
        let mut out = String::new();
        let tests: Vec<TestDecl> = self
            .checked
            .program
            .items
            .iter()
            .filter_map(|item| {
                if let Item::Test(t) = item {
                    Some(t.clone())
                } else {
                    None
                }
            })
            .collect();

        for (idx, t) in tests.iter().enumerate() {
            let _ = writeln!(out, "static bool mn_test_{}(MnCtx* _ctx) {{", idx);
            let sig = FnSig {
                name: format!("__test_{}", idx),
                type_params: Vec::new(),
                self_mode: None,
                params: Vec::new(),
                ret: Type::Unit,
                err: None,
                uses: BTreeSet::new(),
            };
            let mut fc = FnEmitter::new(self, sig, true, Vec::new(), HashMap::new());
            fc.emit_line("(void)_ctx;");
            fc.emit_block_stmts(&t.body);
            fc.emit_drop_all_scopes(None);
            fc.emit_line("return !__atomic_load_n(&_mn_current_test_failed, __ATOMIC_RELAXED);");
            let body_code = fc.finish();
            out.push_str(&body_code);
            let _ = writeln!(out, "}}\n");
        }
        out
    }

    fn emit_main(&mut self) {
        if self.test_mode {
            let tests: Vec<String> = self
                .checked
                .program
                .items
                .iter()
                .filter_map(|item| {
                    if let Item::Test(t) = item {
                        Some(t.name.clone())
                    } else {
                        None
                    }
                })
                .collect();

            let _ = writeln!(self.out, "int main(void) {{");
            let _ = writeln!(self.out, "    int _passed = 0;");
            let _ = writeln!(self.out, "    int _total = {};", tests.len());
            for (idx, name) in tests.iter().enumerate() {
                let name_lit = c_raw_str_lit(name);
                let _ = writeln!(
                    self.out,
                    r#"    {{
        _mn_current_test_failed = false;
        MnCtx _tctx = {{0}};
        bool _ok = mn_test_{idx}(&_tctx);
        _mn_ctx_cleanup(&_tctx);
        if (_ok) {{
            printf("[PASS] %s\n", {name_lit});
            _passed++;
        }} else {{
            printf("[FAIL] %s\n", {name_lit});
        }}
    }}"#
                );
            }
            let _ = writeln!(self.out, "    return (_passed == _total) ? 0 : 1;");
            let _ = writeln!(self.out, "}}");
            return;
        }

        let _ = writeln!(self.out, "int main(int _argc, char** _argv) {{");
        let _ = writeln!(self.out, "    (void)_argc;");
        let _ = writeln!(self.out, "    (void)_argv;");
        if let Some(main_sig) = self.checked.functions.get("main").cloned().or_else(|| {
            self.checked.program.items.iter().find_map(|i| {
                if let Item::Fn(f) = i {
                    if f.name == "main" {
                        Some(self.fn_sig_for_decl(f, &HashMap::new()))
                    } else {
                        None
                    }
                } else {
                    None
                }
            })
        }) {
            let _ = writeln!(self.out, "    MnCtx _ctx_val = {{0}};");
            let _ = writeln!(self.out, "    _ctx_val.argc = _argc;");
            let _ = writeln!(self.out, "    _ctx_val.argv = _argv;");
            let _ = writeln!(self.out, "    MnCtx* _ctx = &_ctx_val;");
            let _ = writeln!(self.out, "    (void)_ctx;");
            let call = if main_sig.uses.is_empty() {
                "mn_fn_main()".to_string()
            } else {
                "mn_fn_main(_ctx)".to_string()
            };
            if let Some(err_ty) = &main_sig.err {
                let try_c = self.c_try_type(&main_sig.ret, err_ty);
                let _ = writeln!(self.out, "    {} _res = {};", try_c, call);
                let _ = writeln!(self.out, "    if (_res.is_err) {{");
                match self.canonical_type(err_ty) {
                    Type::Str => {
                        let _ = writeln!(
                            self.out,
                            "        fprintf(stderr, \"error: %.*s\\n\", (int)_res.val.err.len, _res.val.err.data);"
                        );
                    }
                    Type::Error(ename) => {
                        if let Some(einfo) = self.checked.errors.get(&ename) {
                            let sname = sanitize_ident(&ename);
                            let _ = writeln!(self.out, "        switch (_res.val.err.tag) {{");
                            for v in &einfo.variants {
                                let vname = sanitize_ident(&v.name);
                                let _ = writeln!(
                                    self.out,
                                    "            case MnErrTag_{sname}_{vname}: fprintf(stderr, \"error: {ename}.{}\\n\"); break;",
                                    v.name
                                );
                            }
                            let _ = writeln!(
                                self.out,
                                "            default: fprintf(stderr, \"error: {ename}\\n\"); break;"
                            );
                            let _ = writeln!(self.out, "        }}");
                        } else {
                            let _ = writeln!(
                                self.out,
                                "        fprintf(stderr, \"error: main failed\\n\");"
                            );
                        }
                    }
                    _ => {
                        let _ = writeln!(
                            self.out,
                            "        fprintf(stderr, \"error: main failed\\n\");"
                        );
                    }
                }
                let _ = writeln!(self.out, "        mn_drop_{try_c}(_res);");
                let _ = writeln!(self.out, "        _mn_ctx_cleanup(&_ctx_val);");
                let _ = writeln!(self.out, "        return 1;");
                let _ = writeln!(self.out, "    }}");
                if self.type_needs_drop(&main_sig.ret) || self.type_needs_drop(err_ty) {
                    let _ = writeln!(self.out, "    mn_drop_{try_c}(_res);");
                }
            } else {
                let ret_c = self.c_type(&main_sig.ret);
                if self.type_needs_drop(&main_sig.ret) {
                    let _ = writeln!(self.out, "    {ret_c} _mret = {call};");
                    if let Some(ds) = self.drop_stmt(&main_sig.ret, "_mret") {
                        let _ = writeln!(self.out, "    {ds}");
                    }
                } else {
                    let _ = writeln!(self.out, "    (void){};", call);
                }
            }
            let _ = writeln!(self.out, "    _mn_ctx_cleanup(&_ctx_val);");
        }
        let _ = writeln!(self.out, "    return 0;");
        let _ = writeln!(self.out, "}}");
    }
}

#[derive(Debug, Clone)]
struct LocalEntry {
    monster_name: String,
    c_name: String,
    ty: Type,
    owned: bool,
}

struct ScopeFrame {
    locals: Vec<LocalEntry>,
    is_loop_boundary: bool,
    scope_tracker: Option<String>,
}

struct WithRestore {
    saved_var: String,
    is_local_ctx: bool,
    loop_depth: usize,
}

struct FnEmitter<'a, 'b> {
    cg: &'a mut Codegen<'b>,
    sig: FnSig,
    has_ctx: bool,
    fn_ensures: Vec<Expr>,
    type_subst: HashMap<String, Type>,
    buf: String,
    indent: usize,
    tmp_counter: usize,
    var_counter: usize,
    scopes: Vec<ScopeFrame>,
    declared_c_vars: HashSet<String>,
    temp_frames: Vec<Vec<(String, Type)>>,
    loop_depth: usize,
    with_stack: Vec<WithRestore>,
    scope_stack: Vec<String>,
}

impl<'a, 'b> FnEmitter<'a, 'b> {
    fn new(
        cg: &'a mut Codegen<'b>,
        sig: FnSig,
        has_ctx: bool,
        fn_ensures: Vec<Expr>,
        type_subst: HashMap<String, Type>,
    ) -> Self {
        Self {
            cg,
            sig,
            has_ctx,
            fn_ensures,
            type_subst,
            buf: String::new(),
            indent: 1,
            tmp_counter: 0,
            var_counter: 0,
            scopes: vec![ScopeFrame {
                locals: Vec::new(),
                is_loop_boundary: false,
                scope_tracker: None,
            }],
            declared_c_vars: HashSet::new(),
            temp_frames: Vec::new(),
            loop_depth: 0,
            with_stack: Vec::new(),
            scope_stack: Vec::new(),
        }
    }

    fn finish(self) -> String {
        self.buf
    }

    fn fresh_tmp(&mut self) -> String {
        let id = self.tmp_counter;
        self.tmp_counter += 1;
        format!("_tmp_{}", id)
    }

    fn alloc_local_c_name(&mut self, name: &str) -> String {
        let base = format!("mn_v_{}", sanitize_ident(name));
        if self.declared_c_vars.insert(base.clone()) {
            base
        } else {
            loop {
                let id = self.var_counter;
                self.var_counter += 1;
                let candidate = format!("{}_{}", base, id);
                if self.declared_c_vars.insert(candidate.clone()) {
                    return candidate;
                }
            }
        }
    }

    fn register_param(&mut self, monster_name: &str, c_name: String, ty: Type, owned: bool) {
        self.declared_c_vars.insert(c_name.clone());
        if let Some(top) = self.scopes.last_mut() {
            top.locals.push(LocalEntry {
                monster_name: monster_name.to_string(),
                c_name,
                ty,
                owned,
            });
        }
    }

    fn register_local(&mut self, monster_name: &str, c_name: String, ty: Type) {
        self.declared_c_vars.insert(c_name.clone());
        if let Some(top) = self.scopes.last_mut() {
            top.locals.push(LocalEntry {
                monster_name: monster_name.to_string(),
                c_name,
                ty,
                owned: true,
            });
        }
    }

    fn lookup_local_entry(&self, monster_name: &str) -> Option<LocalEntry> {
        for frame in self.scopes.iter().rev() {
            for entry in frame.locals.iter().rev() {
                if entry.monster_name == monster_name {
                    return Some(entry.clone());
                }
            }
        }
        None
    }

    fn lookup_local(&self, monster_name: &str) -> Option<(String, Type)> {
        self.lookup_local_entry(monster_name)
            .map(|e| (e.c_name, e.ty))
    }

    fn push_scope(&mut self, is_loop_boundary: bool, scope_tracker: Option<String>) {
        self.scopes.push(ScopeFrame {
            locals: Vec::new(),
            is_loop_boundary,
            scope_tracker,
        });
    }

    fn emit_drop_frame(&mut self, frame: &ScopeFrame, exclude_c_name: Option<&str>) {
        if let Some(st) = &frame.scope_tracker {
            self.emit_line(&format!("_mn_scope_cleanup(&{});", st));
        }
        for entry in frame.locals.iter().rev() {
            if !entry.owned {
                continue;
            }
            if exclude_c_name == Some(entry.c_name.as_str()) {
                continue;
            }
            if let Some(ds) = self.cg.drop_stmt(&entry.ty, &entry.c_name) {
                self.emit_line(&ds);
            }
        }
    }

    fn pop_and_drop_scope(&mut self) {
        if let Some(frame) = self.scopes.pop() {
            self.emit_drop_frame(&frame, None);
        }
    }

    fn emit_drop_all_scopes(&mut self, exclude_c_name: Option<&str>) {
        let frames: Vec<ScopeFrame> = self
            .scopes
            .iter()
            .map(|f| ScopeFrame {
                locals: f.locals.clone(),
                is_loop_boundary: f.is_loop_boundary,
                scope_tracker: f.scope_tracker.clone(),
            })
            .collect();
        for frame in frames.iter().rev() {
            self.emit_drop_frame(frame, exclude_c_name);
        }
    }

    fn emit_drop_loop_scopes(&mut self) {
        let mut idx = self.scopes.len();
        while idx > 0 {
            idx -= 1;
            let frame = ScopeFrame {
                locals: self.scopes[idx].locals.clone(),
                is_loop_boundary: self.scopes[idx].is_loop_boundary,
                scope_tracker: self.scopes[idx].scope_tracker.clone(),
            };
            self.emit_drop_frame(&frame, None);
            if frame.is_loop_boundary {
                break;
            }
        }
    }

    fn push_temp_frame(&mut self) {
        self.temp_frames.push(Vec::new());
    }

    fn register_temp(&mut self, name: String, ty: Type) {
        let canon = self.cg.canonical_type(&ty);
        if self.cg.type_needs_drop(&canon) {
            if let Some(top) = self.temp_frames.last_mut() {
                top.push((name, canon));
            }
        }
    }

    fn steal_temp(&mut self, expr_c: &str) -> bool {
        if let Some(top) = self.temp_frames.last_mut() {
            if let Some(pos) = top.iter().rposition(|(n, _)| n == expr_c) {
                top.remove(pos);
                return true;
            }
        }
        false
    }

    fn take_or_retain(&mut self, expr_c: &str, ty: &Type) -> String {
        let canon = self.cg.canonical_type(ty);
        if !self.cg.type_needs_drop(&canon) {
            return expr_c.to_string();
        }
        if self.steal_temp(expr_c) {
            expr_c.to_string()
        } else {
            self.cg.retain_expr(&canon, expr_c)
        }
    }

    #[allow(dead_code)]
    fn flush_temp_frame_keep(&mut self, keep: Option<&str>) {
        if let Some(top) = self.temp_frames.last_mut() {
            let items = std::mem::take(top);
            for (tname, tty) in items.into_iter().rev() {
                if keep == Some(tname.as_str()) {
                    continue;
                }
                if let Some(ds) = self.cg.drop_stmt(&tty, &tname) {
                    self.emit_line(&ds);
                }
            }
        }
    }

    fn pop_and_flush_temp_frame(&mut self, keep: Option<&str>) {
        if let Some(items) = self.temp_frames.pop() {
            for (tname, tty) in items.into_iter().rev() {
                if keep == Some(tname.as_str()) {
                    continue;
                }
                if let Some(ds) = self.cg.drop_stmt(&tty, &tname) {
                    self.emit_line(&ds);
                }
            }
        }
    }

    fn flush_all_temp_frames(&mut self, keep: Option<&str>) {
        let frames: Vec<Vec<(String, Type)>> = self.temp_frames.clone();
        for items in frames.iter().rev() {
            for (tname, tty) in items.iter().rev() {
                if keep == Some(tname.as_str()) {
                    continue;
                }
                if let Some(ds) = self.cg.drop_stmt(tty, tname) {
                    self.emit_line(&ds);
                }
            }
        }
    }

    fn emit_line(&mut self, line: &str) {
        for _ in 0..self.indent {
            self.buf.push_str("    ");
        }
        self.buf.push_str(line);
        self.buf.push('\n');
    }

    fn subst_type(&self, ty: &Type) -> Type {
        Codegen::subst_type_with(ty, &self.type_subst)
    }

    fn raw_node_type(&self, span: Span) -> Option<Type> {
        self.cg
            .checked
            .node_types
            .get(&(span.start, span.end))
            .map(|t| self.subst_type(t))
    }

    fn node_type(&self, span: Span) -> Option<Type> {
        self.raw_node_type(span)
    }

    fn node_error(&self, span: Span) -> Option<Type> {
        self.cg
            .checked
            .node_errors
            .get(&(span.start, span.end))
            .map(|t| self.subst_type(t))
    }

    fn generic_call_args(&self, call_expr: &Expr) -> Vec<Type> {
        if let Some(args) = self
            .cg
            .checked
            .generic_calls
            .get(&(call_expr.span.start, call_expr.span.end))
        {
            return args.iter().map(|a| self.subst_type(a)).collect();
        }
        if let ExprKind::Call {
            callee, type_args, ..
        } = &call_expr.kind
        {
            if let Some(args) = self
                .cg
                .checked
                .generic_calls
                .get(&(callee.span.start, callee.span.end))
            {
                return args.iter().map(|a| self.subst_type(a)).collect();
            }
            if !type_args.is_empty() {
                return type_args
                    .iter()
                    .map(|te| self.cg.resolve_type_expr_with(te, &self.type_subst))
                    .collect();
            }
        }
        Vec::new()
    }

    fn raw_expr_type(&self, expr: &Expr) -> Type {
        if let Some(t) = self.raw_node_type(expr.span) {
            return t;
        }
        match &expr.kind {
            ExprKind::Ident(n) => {
                if let Some((_, ty)) = self.lookup_local(n) {
                    return ty;
                }
                Type::Unknown
            }
            ExprKind::Field { base, name } => {
                if let Type::Struct(sname) = self.cg.canonical_type(&self.raw_expr_type(base)) {
                    if let Some(sinfo) = self.cg.checked.structs.get(&sname) {
                        if let Some((_, fty)) = sinfo.fields.iter().find(|(fn_, _)| fn_ == name) {
                            return self.subst_type(fty);
                        }
                    }
                } else if let Type::GenericStruct(sname, args) =
                    self.cg.canonical_type(&self.raw_expr_type(base))
                {
                    for (fn_, ft) in self
                        .cg
                        .struct_fields(&Type::GenericStruct(sname, args))
                    {
                        if fn_ == *name {
                            return ft;
                        }
                    }
                }
                self.expr_type(expr)
            }
            _ => self.expr_type(expr),
        }
    }

    fn expr_type(&self, expr: &Expr) -> Type {
        if let Some(t) = self.node_type(expr.span) {
            return self.cg.canonical_type(&t);
        }
        match &expr.kind {
            ExprKind::Int(_) => Type::Int,
            ExprKind::Float(_) => Type::Float,
            ExprKind::Bool(_) => Type::Bool,
            ExprKind::Str(_) => Type::Str,
            ExprKind::Unit => Type::Unit,
            ExprKind::Ident(n) => {
                if let Some((_, ty)) = self.lookup_local(n) {
                    return self.cg.canonical_type(&ty);
                }
                Type::Unknown
            }
            ExprKind::StructLit {
                name, type_args, ..
            } => {
                if let Some(gargs) = self
                    .cg
                    .checked
                    .generic_calls
                    .get(&(expr.span.start, expr.span.end))
                {
                    let sub: Vec<Type> = gargs.iter().map(|a| self.subst_type(a)).collect();
                    return Type::GenericStruct(name.clone(), sub);
                }
                if !type_args.is_empty() {
                    let sub: Vec<Type> = type_args
                        .iter()
                        .map(|te| self.cg.resolve_type_expr_with(te, &self.type_subst))
                        .collect();
                    return Type::GenericStruct(name.clone(), sub);
                }
                Type::Struct(name.clone())
            }
            ExprKind::Unary { op, expr: inner } => match op {
                UnaryOp::Not => Type::Bool,
                UnaryOp::Neg => self.expr_type(inner),
            },
            ExprKind::Binary { op, left, .. } => match op {
                BinOp::Eq
                | BinOp::Neq
                | BinOp::Lt
                | BinOp::Lte
                | BinOp::Gt
                | BinOp::Gte
                | BinOp::And
                | BinOp::Or => Type::Bool,
                _ => self.expr_type(left),
            },
            ExprKind::Call {
                callee, type_args, ..
            } => {
                if let Some((tname, mname)) = self
                    .cg
                    .checked
                    .method_targets
                    .get(&(expr.span.start, expr.span.end))
                    .or_else(|| {
                        self.cg
                            .checked
                            .method_targets
                            .get(&(callee.span.start, callee.span.end))
                    })
                {
                    if let Some(msig) = self
                        .cg
                        .checked
                        .methods
                        .get(&(tname.clone(), mname.clone()))
                    {
                        return self.cg.canonical_type(&self.subst_type(&msig.ret));
                    }
                }
                if let ExprKind::Ident(name) = &callee.kind {
                    if name == "Int32" {
                        return Type::Int32;
                    }
                    if name == "Byte" {
                        return Type::Byte;
                    }
                    if let Some(sig) = self.cg.checked.functions.get(name) {
                        let gargs = self.generic_call_args(expr);
                        if !gargs.is_empty() && !sig.type_params.is_empty() {
                            let subst: HashMap<String, Type> = sig
                                .type_params
                                .iter()
                                .zip(gargs.iter())
                                .map(|((tp, _), a)| (tp.clone(), a.clone()))
                                .collect();
                            return self
                                .cg
                                .canonical_type(&Codegen::subst_type_with(&sig.ret, &subst));
                        }
                        return self.cg.canonical_type(&self.subst_type(&sig.ret));
                    }
                    if self.cg.checked.type_aliases.contains_key(name) {
                        return self.cg.canonical_type(&Type::Distinct(name.clone()));
                    }
                }
                if let ExprKind::Field { base, name } = &callee.kind {
                    if let ExprKind::Ident(obj) = &base.kind {
                        match (obj.as_str(), name.as_str()) {
                            ("Io", _) => return Type::Unit,
                            ("Clock", "now_ms") => return Type::Int,
                            ("Rand", "int") => return Type::Int,
                            ("Env", "get") => return Type::Option(Box::new(Type::Str)),
                            ("Net", "http_get") | ("Net", "http_post") => {
                                return Type::Result(Box::new(Type::Str), Box::new(Type::Str))
                            }
                            ("Json", "encode") => return Type::Str,
                            ("Json", "decode") => {
                                if let Some(te) = type_args.first() {
                                    let t = self.cg.resolve_type_expr_with(te, &self.type_subst);
                                    return Type::Result(
                                        Box::new(self.cg.canonical_type(&t)),
                                        Box::new(Type::Str),
                                    );
                                }
                            }
                            ("Int", "to_str")
                            | ("Int32", "to_str")
                            | ("Byte", "to_str")
                            | ("Float", "to_str")
                            | ("Bool", "to_str") => return Type::Str,
                            ("Int32", "from_int") => return Type::Int32,
                            ("Int32", "to_int") | ("Byte", "to_int") => return Type::Int,
                            ("Int32", "parse") => {
                                return Type::Result(Box::new(Type::Int32), Box::new(Type::Str))
                            }
                            ("Byte", "from_int") => return Type::Byte,
                            ("Int", "div") => return Type::Option(Box::new(Type::Int)),
                            ("Str", "len") => return Type::Int,
                            ("Str", "contains") => return Type::Bool,
                            ("Str", "trim") => return Type::Str,
                            _ => {
                                if let Some(alias) = self.cg.checked.type_aliases.get(obj) {
                                    if name == "parse" {
                                        return Type::Result(
                                            Box::new(self.cg.canonical_type(&alias.base)),
                                            Box::new(Type::Str),
                                        );
                                    }
                                }
                                if self.cg.checked.enums.contains_key(obj) {
                                    return Type::Enum(obj.clone());
                                }
                                if self.cg.checked.errors.contains_key(obj) {
                                    return Type::Error(obj.clone());
                                }
                            }
                        }
                    }
                    let bty = self.expr_type(base);
                    if let Type::Task(inner) = bty {
                        if name == "join" {
                            return self.cg.canonical_type(&inner);
                        }
                    }
                }
                Type::Unknown
            }
            ExprKind::Field { base, name } => {
                if let ExprKind::Ident(obj) = &base.kind {
                    if self.cg.checked.enums.contains_key(obj) {
                        return Type::Enum(obj.clone());
                    }
                    if self.cg.checked.errors.contains_key(obj) {
                        return Type::Error(obj.clone());
                    }
                }
                let bty = self.expr_type(base);
                if name == "value" {
                    if let Some(raw) = self.raw_node_type(base.span) {
                        if matches!(raw, Type::Distinct(_)) {
                            return self.cg.canonical_type(&raw);
                        }
                    }
                }
                if matches!(bty, Type::Struct(_) | Type::GenericStruct(_, _)) {
                    for (fn_, ft) in self.cg.struct_fields(&bty) {
                        if fn_ == *name {
                            return self.cg.canonical_type(&ft);
                        }
                    }
                }
                Type::Unknown
            }
            ExprKind::If {
                then_block,
                else_block,
                ..
            } => {
                if else_block.is_none() {
                    Type::Unit
                } else if let Some(Stmt::Expr(e)) = then_block.stmts.last() {
                    self.expr_type(e)
                } else {
                    Type::Unit
                }
            }
            ExprKind::With { body, .. }
            | ExprKind::Scope { body }
            | ExprKind::Block(body) => {
                if let Some(Stmt::Expr(e)) = body.stmts.last() {
                    self.expr_type(e)
                } else {
                    Type::Unit
                }
            }
            ExprKind::Spawn { expr: inner } => {
                Type::Task(Box::new(self.expr_type(inner)))
            }
            ExprKind::Match { arms, .. } => arms
                .first()
                .map(|a| self.expr_type(&a.body))
                .unwrap_or(Type::Unit),
            ExprKind::NullCoalesce { fallback, .. } => self.expr_type(fallback),
            ExprKind::Try(inner) => match self.expr_type(inner) {
                Type::Result(ok, _) => self.cg.canonical_type(&ok),
                other => other,
            },
            ExprKind::Catch { expr: inner, .. } => match self.expr_type(inner) {
                Type::Result(ok, _) => self.cg.canonical_type(&ok),
                other => other,
            },
            ExprKind::List(elems) => elems
                .first()
                .map(|e| Type::List(Box::new(self.expr_type(e))))
                .unwrap_or(Type::Unknown),
            ExprKind::Index { base, .. } => match self.expr_type(base) {
                Type::List(inner) => Type::Option(inner),
                Type::Map(_, v) => Type::Option(v),
                _ => Type::Unknown,
            },
        }
    }

    fn emit_restore_with_all(&mut self) {
        for i in (0..self.with_stack.len()).rev() {
            let sv = self.with_stack[i].saved_var.clone();
            let is_local = self.with_stack[i].is_local_ctx;
            if is_local {
                self.emit_line("_mn_ctx_cleanup(_ctx);");
            } else {
                self.emit_line(&format!("_mn_ctx_restore(_ctx, &{});", sv));
            }
        }
    }

    fn emit_restore_with_in_loop(&mut self) {
        let cur_loop = self.loop_depth;
        for i in (0..self.with_stack.len()).rev() {
            if self.with_stack[i].loop_depth >= cur_loop {
                let sv = self.with_stack[i].saved_var.clone();
                let is_local = self.with_stack[i].is_local_ctx;
                if is_local {
                    self.emit_line("_mn_ctx_cleanup(_ctx);");
                } else {
                    self.emit_line(&format!("_mn_ctx_restore(_ctx, &{});", sv));
                }
            }
        }
    }

    fn emit_return_expr(&mut self, expr: Option<&Expr>) {
        let ret_ty = self.cg.canonical_type(&self.sig.ret);
        let ret_c = self.cg.c_type(&ret_ty);
        let ensures = self.fn_ensures.clone();

        let (ret_val_var, moved_local_c) = if let Some(e) = expr {
            let mut moved_local: Option<String> = None;
            let raw_val = if let ExprKind::Ident(name) = &e.kind {
                if let Some(entry) = self.lookup_local_entry(name) {
                    if entry.owned {
                        moved_local = Some(entry.c_name.clone());
                        entry.c_name
                    } else {
                        self.cg.retain_expr(&ret_ty, &entry.c_name)
                    }
                } else {
                    self.emit_expr(e)
                }
            } else {
                let v = self.emit_expr(e);
                self.take_or_retain(&v, &ret_ty)
            };
            let rvar = self.fresh_tmp();
            self.emit_line(&format!("{} {} = {};", ret_c, rvar, raw_val));
            self.flush_all_temp_frames(None);
            (rvar, moved_local)
        } else {
            self.flush_all_temp_frames(None);
            (self.cg.zero_init(&ret_ty).to_string(), None)
        };

        if !ensures.is_empty() {
            self.push_scope(false, None);
            self.register_param("result", ret_val_var.clone(), ret_ty.clone(), false);
            for ens in &ensures {
                self.push_temp_frame();
                let cond = self.emit_expr(ens);
                self.emit_line(&format!(
                    "if (!({})) {{ _mn_fail_runtime({}); }}",
                    cond,
                    c_raw_str_lit(&format!("contract failed: ensures in {}", self.sig.name))
                ));
                self.pop_and_flush_temp_frame(None);
            }
            self.scopes.pop();
        }

        self.emit_restore_with_all();
        self.emit_drop_all_scopes(moved_local_c.as_deref());

        if let Some(err_ty) = self.sig.err.clone() {
            let try_c = self.cg.c_try_type(&ret_ty, &err_ty);
            let res_tmp = self.fresh_tmp();
            self.emit_line(&format!("{} {} = {{0}};", try_c, res_tmp));
            self.emit_line(&format!("{}.is_err = false;", res_tmp));
            self.emit_line(&format!("{}.val.ok = {};", res_tmp, ret_val_var));
            self.emit_line(&format!("return {};", res_tmp));
        } else {
            self.emit_line(&format!("return {};", ret_val_var));
        }
    }

    fn emit_fn_body(&mut self, body: &Block) {
        let ret_ty = self.cg.canonical_type(&self.sig.ret);
        let len = body.stmts.len();
        if len == 0 {
            self.emit_return_expr(None);
            return;
        }
        for stmt in &body.stmts[..len - 1] {
            self.emit_stmt(stmt);
        }
        let last = &body.stmts[len - 1];
        match last {
            Stmt::Expr(e) => {
                if ret_ty != Type::Unit && ret_ty != Type::Unknown {
                    self.push_temp_frame();
                    self.emit_return_expr(Some(e));
                    self.temp_frames.pop();
                } else {
                    self.push_temp_frame();
                    let v = self.emit_expr(e);
                    self.emit_line(&format!("(void)({});", v));
                    self.pop_and_flush_temp_frame(None);
                    self.emit_return_expr(None);
                }
            }
            Stmt::Return { .. } | Stmt::Fail { .. } => {
                self.emit_stmt(last);
            }
            _ => {
                self.emit_stmt(last);
                self.emit_return_expr(None);
            }
        }
    }

    fn emit_block_stmts(&mut self, block: &Block) {
        for stmt in &block.stmts {
            self.emit_stmt(stmt);
        }
    }

    fn emit_block_value(&mut self, block: &Block, target_var: Option<&str>, expected_ty: &Type) {
        let len = block.stmts.len();
        if len == 0 {
            return;
        }
        for stmt in &block.stmts[..len - 1] {
            self.emit_stmt(stmt);
        }
        let last = &block.stmts[len - 1];
        if let Some(tvar) = target_var {
            if let Stmt::Expr(e) = last {
                self.push_temp_frame();
                let v = self.emit_expr(e);
                let canon_expected = self.cg.canonical_type(expected_ty);
                let actual = self.cg.canonical_type(&self.expr_type(e));
                if canon_expected != Type::Unit
                    && canon_expected != Type::Unknown
                    && actual == canon_expected
                {
                    let owned = self.take_or_retain(&v, &canon_expected);
                    self.emit_line(&format!("{} = {};", tvar, owned));
                } else {
                    self.emit_line(&format!("(void)({});", v));
                }
                self.pop_and_flush_temp_frame(None);
                return;
            }
        }
        self.emit_stmt(last);
    }

    fn emit_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let {
                name,
                ty,
                value,
                span,
                ..
            } => {
                self.push_temp_frame();
                let resolved_ty = self
                    .node_type(*span)
                    .or_else(|| self.node_type(value.span))
                    .or_else(|| ty.as_ref().map(|t| self.cg.resolve_type_expr_with(t, &self.type_subst)))
                    .unwrap_or_else(|| self.expr_type(value));
                let canon = self.cg.canonical_type(&resolved_ty);
                let val_c = self.emit_expr(value);
                if name == "_" {
                    self.emit_line(&format!("(void)({});", val_c));
                    self.pop_and_flush_temp_frame(None);
                } else {
                    let owned_val = self.take_or_retain(&val_c, &canon);
                    let c_name = self.alloc_local_c_name(name);
                    let c_ty = self.cg.c_type(&canon);
                    self.emit_line(&format!("{} {} = {};", c_ty, c_name, owned_val));
                    if matches!(canon, Type::Task(_)) {
                        self.emit_line(&format!("(void){};", c_name));
                    }
                    self.pop_and_flush_temp_frame(None);
                    self.register_local(name, c_name, canon);
                }
            }
            Stmt::Assign { target, value, .. } => {
                self.push_temp_frame();
                let target_ty = self.expr_type(target);
                let val_c = self.emit_expr(value);
                let new_val = self.take_or_retain(&val_c, &target_ty);
                let lhs = self.emit_lvalue(target);
                let new_tmp = self.fresh_tmp();
                let c_ty = self.cg.c_type(&target_ty);
                self.emit_line(&format!("{} {} = {};", c_ty, new_tmp, new_val));
                if let Some(ds) = self.cg.drop_stmt(&target_ty, &lhs) {
                    self.emit_line(&ds);
                }
                self.emit_line(&format!("{} = {};", lhs, new_tmp));
                self.pop_and_flush_temp_frame(None);
            }
            Stmt::Return { value, .. } => {
                self.push_temp_frame();
                self.emit_return_expr(value.as_ref());
                self.temp_frames.pop();
            }
            Stmt::Fail { value, .. } => {
                self.push_temp_frame();
                let ret_ty = self.cg.canonical_type(&self.sig.ret);
                let err_ty = self
                    .sig
                    .err
                    .clone()
                    .map(|e| self.subst_type(&e))
                    .unwrap_or_else(|| self.expr_type(value));
                let err_canon = self.cg.canonical_type(&err_ty);
                let mut moved_local: Option<String> = None;
                let err_val = if let ExprKind::Ident(name) = &value.kind {
                    if let Some(entry) = self.lookup_local_entry(name) {
                        if entry.owned {
                            moved_local = Some(entry.c_name.clone());
                            entry.c_name
                        } else {
                            self.cg.retain_expr(&err_canon, &entry.c_name)
                        }
                    } else {
                        self.emit_expr(value)
                    }
                } else {
                    let v = self.emit_expr(value);
                    self.take_or_retain(&v, &err_canon)
                };
                let try_c = self.cg.c_try_type(&ret_ty, &err_canon);
                let res_tmp = self.fresh_tmp();
                self.emit_line(&format!("{} {} = {{0}};", try_c, res_tmp));
                self.emit_line(&format!("{}.is_err = true;", res_tmp));
                self.emit_line(&format!("{}.val.err = {};", res_tmp, err_val));
                self.pop_and_flush_temp_frame(None);
                self.flush_all_temp_frames(None);
                self.emit_restore_with_all();
                self.emit_drop_all_scopes(moved_local.as_deref());
                self.emit_line(&format!("return {};", res_tmp));
            }
            Stmt::Break(_) => {
                self.flush_all_temp_frames(None);
                self.emit_restore_with_in_loop();
                self.emit_drop_loop_scopes();
                self.emit_line("break;");
            }
            Stmt::Continue(_) => {
                self.flush_all_temp_frames(None);
                self.emit_restore_with_in_loop();
                self.emit_drop_loop_scopes();
                self.emit_line("continue;");
            }
            Stmt::While { cond, body, .. } => {
                self.emit_line("while (1) {");
                self.indent += 1;
                self.loop_depth += 1;
                self.push_temp_frame();
                let cond_c = self.emit_expr(cond);
                let cond_tmp = self.fresh_tmp();
                self.emit_line(&format!("bool {} = ({});", cond_tmp, cond_c));
                self.pop_and_flush_temp_frame(None);
                self.emit_line(&format!("if (!({})) {{ break; }}", cond_tmp));
                self.push_scope(true, None);
                self.emit_block_stmts(body);
                self.pop_and_drop_scope();
                self.loop_depth -= 1;
                self.indent -= 1;
                self.emit_line("}");
            }
            Stmt::Loop { body, .. } => {
                self.emit_line("for (;;) {");
                self.indent += 1;
                self.loop_depth += 1;
                self.push_scope(true, None);
                self.emit_block_stmts(body);
                self.pop_and_drop_scope();
                self.loop_depth -= 1;
                self.indent -= 1;
                self.emit_line("}");
            }
            Stmt::For {
                var, iter, body, ..
            } => match iter {
                ForIter::Range {
                    start,
                    end,
                    inclusive,
                } => {
                    self.push_temp_frame();
                    let s_c = self.emit_expr(start);
                    let e_c = self.emit_expr(end);
                    let s_tmp = self.fresh_tmp();
                    let e_tmp = self.fresh_tmp();
                    self.emit_line(&format!("int64_t {} = {};", s_tmp, s_c));
                    self.emit_line(&format!("int64_t {} = {};", e_tmp, e_c));
                    self.pop_and_flush_temp_frame(None);
                    let loop_var = if var == "_" {
                        self.fresh_tmp()
                    } else {
                        self.alloc_local_c_name(var)
                    };
                    let cmp = if *inclusive { "<=" } else { "<" };
                    self.emit_line(&format!(
                        "for (int64_t {0} = {1}; {0} {2} {3}; {0}++) {{",
                        loop_var, s_tmp, cmp, e_tmp
                    ));
                    self.indent += 1;
                    self.loop_depth += 1;
                    self.push_scope(true, None);
                    if var != "_" {
                        self.register_local(var, loop_var, Type::Int);
                    }
                    self.emit_block_stmts(body);
                    self.pop_and_drop_scope();
                    self.loop_depth -= 1;
                    self.indent -= 1;
                    self.emit_line("}");
                }
                ForIter::Expr(list_expr) => {
                    self.push_temp_frame();
                    let list_ty = self.expr_type(list_expr);
                    let elem_ty = match &list_ty {
                        Type::List(inner) => (**inner).clone(),
                        _ => Type::Unknown,
                    };
                    let list_c_ty = self.cg.c_type(&list_ty);
                    let list_val = self.emit_expr(list_expr);
                    let list_owned = self.take_or_retain(&list_val, &list_ty);
                    let list_tmp = self.fresh_tmp();
                    self.emit_line(&format!("{} {} = {};", list_c_ty, list_tmp, list_owned));
                    self.pop_and_flush_temp_frame(None);

                    self.push_scope(false, None);
                    self.register_local("__for_list", list_tmp.clone(), list_ty.clone());

                    let idx_tmp = self.fresh_tmp();
                    self.emit_line(&format!(
                        "for (int64_t {0} = 0; {0} < {1}.len; {0}++) {{",
                        idx_tmp, list_tmp
                    ));
                    self.indent += 1;
                    self.loop_depth += 1;
                    self.push_scope(true, None);
                    if var != "_" {
                        let elem_c_ty = self.cg.c_type(&elem_ty);
                        let elem_var = self.alloc_local_c_name(var);
                        let elem_access = format!("{}.data[{}]", list_tmp, idx_tmp);
                        let retained = self.cg.retain_expr(&elem_ty, &elem_access);
                        self.emit_line(&format!("{} {} = {};", elem_c_ty, elem_var, retained));
                        self.register_local(var, elem_var, elem_ty);
                    }
                    self.emit_block_stmts(body);
                    self.pop_and_drop_scope();
                    self.loop_depth -= 1;
                    self.indent -= 1;
                    self.emit_line("}");
                    self.pop_and_drop_scope();
                }
            },
            Stmt::Expr(expr) => {
                self.push_temp_frame();
                let v = self.emit_expr(expr);
                self.emit_line(&format!("(void)({});", v));
                self.pop_and_flush_temp_frame(None);
            }
        }
    }

    fn emit_lvalue(&mut self, expr: &Expr) -> String {
        match &expr.kind {
            ExprKind::Ident(name) => {
                if let Some((cname, _)) = self.lookup_local(name) {
                    cname
                } else {
                    format!("mn_v_{}", sanitize_ident(name))
                }
            }
            ExprKind::Field { base, name } => {
                if name == "value" {
                    if let Some(raw) = self.raw_node_type(base.span) {
                        if matches!(raw, Type::Distinct(_)) {
                            return self.emit_lvalue(base);
                        }
                    }
                }
                let b = self.emit_lvalue(base);
                format!("{}.mn_f_{}", b, sanitize_ident(name))
            }
            _ => self.emit_expr(expr),
        }
    }

    fn is_lvalue(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Ident(name) => self.lookup_local(name).is_some(),
            ExprKind::Field { base, .. } => self.is_lvalue(base),
            _ => false,
        }
    }

    fn emit_expr(&mut self, expr: &Expr) -> String {
        match &expr.kind {
            ExprKind::Int(n) => match self.expr_type(expr) {
                Type::Int32 => format!("((int32_t)({}))", c_int_lit(*n)),
                Type::Byte => format!("((uint8_t)({}))", c_int_lit(*n)),
                _ => c_int_lit(*n),
            },
            ExprKind::Float(f) => c_float_lit(*f),
            ExprKind::Bool(b) => (if *b { "true" } else { "false" }).to_string(),
            ExprKind::Str(s) => c_str_lit(s),
            ExprKind::Unit => "((uint8_t)0)".to_string(),
            ExprKind::Ident(name) => {
                if let Some((cname, _)) = self.lookup_local(name) {
                    return cname;
                }
                if name == "None" {
                    let ty = self.expr_type(expr);
                    let ct = self.cg.c_type(&ty);
                    let tmp = self.fresh_tmp();
                    self.emit_line(&format!("{} {} = {{0}};", ct, tmp));
                    self.emit_line(&format!("{}.is_some = false;", tmp));
                    return tmp;
                }
                let ty = self.expr_type(expr);
                match &ty {
                    Type::Enum(ename) => {
                        let tmp = self.fresh_tmp();
                        self.emit_line(&format!("MnE_{} {} = {{0}};", sanitize_ident(ename), tmp));
                        self.emit_line(&format!(
                            "{}.tag = MnTag_{}_{};",
                            tmp,
                            sanitize_ident(ename),
                            sanitize_ident(name)
                        ));
                        return tmp;
                    }
                    Type::GenericEnum(_ename, _) => {
                        let ct = self.cg.c_type(&ty);
                        let tag_suf = ct.strip_prefix("MnE_").unwrap_or(&ct);
                        let tmp = self.fresh_tmp();
                        self.emit_line(&format!("{} {} = {{0}};", ct, tmp));
                        self.emit_line(&format!(
                            "{}.tag = MnTag_{}_{};",
                            tmp,
                            tag_suf,
                            sanitize_ident(name)
                        ));
                        return tmp;
                    }
                    Type::Error(ename) => {
                        let tmp = self.fresh_tmp();
                        self.emit_line(&format!(
                            "MnErr_{} {} = {{0}};",
                            sanitize_ident(ename),
                            tmp
                        ));
                        self.emit_line(&format!(
                            "{}.tag = MnErrTag_{}_{};",
                            tmp,
                            sanitize_ident(ename),
                            sanitize_ident(name)
                        ));
                        return tmp;
                    }
                    _ => {}
                }
                format!("mn_v_{}", sanitize_ident(name))
            }
            ExprKind::List(elems) => {
                let list_ty = self.expr_type(expr);
                let (list_c, elem_ty) = match &list_ty {
                    Type::List(inner) => (self.cg.c_type(&list_ty), (**inner).clone()),
                    _ => {
                        let et = elems
                            .first()
                            .map(|e| self.expr_type(e))
                            .unwrap_or(Type::Int);
                        let lt = Type::List(Box::new(et.clone()));
                        (self.cg.c_type(&lt), et)
                    }
                };
                let elem_id = self.cg.c_type_id(&elem_ty);
                let tmp = self.fresh_tmp();
                self.emit_line(&format!("{} {} = mn_list_{}_new();", list_c, tmp, elem_id));
                self.register_temp(tmp.clone(), Type::List(Box::new(elem_ty)));
                for el in elems {
                    let el_c = self.emit_expr(el);
                    self.emit_line(&format!("mn_list_{}_push(&{}, {});", elem_id, tmp, el_c));
                }
                tmp
            }
            ExprKind::StructLit {
                name,
                type_args,
                fields,
            } => {
                let struct_ty = match self.expr_type(expr) {
                    t @ (Type::Struct(_) | Type::GenericStruct(_, _)) => t,
                    _ => {
                        if let Some(gargs) = self
                            .cg
                            .checked
                            .generic_calls
                            .get(&(expr.span.start, expr.span.end))
                        {
                            let sub: Vec<Type> = gargs.iter().map(|a| self.subst_type(a)).collect();
                            Type::GenericStruct(name.clone(), sub)
                        } else if !type_args.is_empty() {
                            let sub: Vec<Type> = type_args
                                .iter()
                                .map(|te| self.cg.resolve_type_expr_with(te, &self.type_subst))
                                .collect();
                            Type::GenericStruct(name.clone(), sub)
                        } else {
                            Type::Struct(name.clone())
                        }
                    }
                };
                let s_fields = self.cg.struct_fields(&struct_ty);
                let struct_c = self.cg.c_type(&struct_ty);
                let mut evaled = Vec::with_capacity(fields.len());
                for (fname, fexpr) in fields {
                    let fty = s_fields
                        .iter()
                        .find(|(n, _)| n == fname)
                        .map(|(_, t)| t.clone())
                        .unwrap_or_else(|| self.expr_type(fexpr));
                    let v = self.emit_expr(fexpr);
                    let owned = self.take_or_retain(&v, &fty);
                    evaled.push((fname.clone(), owned));
                }
                let tmp = self.fresh_tmp();
                self.emit_line(&format!("{} {} = {{0}};", struct_c, tmp));
                for (fname, val) in evaled {
                    self.emit_line(&format!(
                        "{}.mn_f_{} = {};",
                        tmp,
                        sanitize_ident(&fname),
                        val
                    ));
                }
                self.register_temp(tmp.clone(), struct_ty);
                tmp
            }
            ExprKind::Field { base, name } => {
                if let ExprKind::Ident(obj) = &base.kind {
                    if self.lookup_local(obj).is_none() {
                        if obj == "Option" && name == "None" {
                            let ty = self.expr_type(expr);
                            let ct = self.cg.c_type(&ty);
                            let tmp = self.fresh_tmp();
                            self.emit_line(&format!("{} {} = {{0}};", ct, tmp));
                            self.emit_line(&format!("{}.is_some = false;", tmp));
                            return tmp;
                        }
                        if self.cg.checked.enums.contains_key(obj) {
                            let ety = self.expr_type(expr);
                            let ct = self.cg.c_type(&ety);
                            let tag_suf = ct.strip_prefix("MnE_").unwrap_or(&ct);
                            let tmp = self.fresh_tmp();
                            self.emit_line(&format!("{} {} = {{0}};", ct, tmp));
                            self.emit_line(&format!(
                                "{}.tag = MnTag_{}_{};",
                                tmp,
                                tag_suf,
                                sanitize_ident(name)
                            ));
                            return tmp;
                        }
                        if self.cg.checked.errors.contains_key(obj) {
                            let tmp = self.fresh_tmp();
                            self.emit_line(&format!(
                                "MnErr_{} {} = {{0}};",
                                sanitize_ident(obj),
                                tmp
                            ));
                            self.emit_line(&format!(
                                "{}.tag = MnErrTag_{}_{};",
                                tmp,
                                sanitize_ident(obj),
                                sanitize_ident(name)
                            ));
                            return tmp;
                        }
                    }
                }
                let base_c = self.emit_expr(base);
                if name == "value" {
                    if let Some(raw) = self.raw_node_type(base.span) {
                        if matches!(raw, Type::Distinct(_)) {
                            return base_c;
                        }
                    }
                }
                format!("({}).mn_f_{}", base_c, sanitize_ident(name))
            }
            ExprKind::Index { base, index } => {
                let bty = self.expr_type(base);
                let b_c = self.emit_expr(base);
                let i_c = self.emit_expr(index);
                match bty {
                    Type::List(inner) => {
                        let inner_id = self.cg.c_type_id(&inner);
                        let opt_ty = Type::Option(inner);
                        let opt_c = self.cg.c_type(&opt_ty);
                        let tmp = self.fresh_tmp();
                        self.emit_line(&format!(
                            "{} {} = mn_list_{}_get({}, {});",
                            opt_c, tmp, inner_id, b_c, i_c
                        ));
                        self.register_temp(tmp.clone(), opt_ty);
                        tmp
                    }
                    Type::Map(k, v) => {
                        let kid = self.cg.c_type_id(&k);
                        let vid = self.cg.c_type_id(&v);
                        let opt_ty = Type::Option(v);
                        let opt_c = self.cg.c_type(&opt_ty);
                        let tmp = self.fresh_tmp();
                        self.emit_line(&format!(
                            "{} {} = mn_map_{}_{}_get({}, {});",
                            opt_c, tmp, kid, vid, b_c, i_c
                        ));
                        self.register_temp(tmp.clone(), opt_ty);
                        tmp
                    }
                    _ => "0".to_string(),
                }
            }
            ExprKind::Call {
                callee,
                type_args,
                args,
            } => self.emit_call(expr, callee, type_args, args),
            ExprKind::Unary { op, expr: inner } => {
                let inner_c = self.emit_expr(inner);
                match op {
                    UnaryOp::Neg => format!("(-({}))", inner_c),
                    UnaryOp::Not => format!("(!({}))", inner_c),
                }
            }
            ExprKind::Binary { op, left, right } => self.emit_binary(*op, left, right),
            ExprKind::Try(inner) => self.emit_try(expr, inner),
            ExprKind::Catch {
                expr: inner,
                err_var,
                handler,
            } => self.emit_catch(expr, inner, err_var, handler),
            ExprKind::NullCoalesce { expr: opt, fallback } => {
                let res_ty = self.expr_type(expr);
                let res_c = self.cg.c_type(&res_ty);
                let opt_c = self.emit_expr(opt);
                let opt_tmp = self.fresh_tmp();
                let opt_ty = self.expr_type(opt);
                let opt_c_ty = self.cg.c_type(&opt_ty);
                self.emit_line(&format!("{} {} = {};", opt_c_ty, opt_tmp, opt_c));
                let res_tmp = self.fresh_tmp();
                self.emit_line(&format!(
                    "{} {} = {};",
                    res_c,
                    res_tmp,
                    self.cg.zero_init(&res_ty)
                ));
                self.emit_line(&format!("if ({}.is_some) {{", opt_tmp));
                self.indent += 1;
                let retained_ok = self.cg.retain_expr(&res_ty, &format!("{}.val", opt_tmp));
                self.emit_line(&format!("{} = {};", res_tmp, retained_ok));
                self.indent -= 1;
                self.emit_line("} else {");
                self.indent += 1;
                self.push_temp_frame();
                let fb_c = self.emit_expr(fallback);
                let owned_fb = self.take_or_retain(&fb_c, &res_ty);
                self.emit_line(&format!("{} = {};", res_tmp, owned_fb));
                self.pop_and_flush_temp_frame(None);
                self.indent -= 1;
                self.emit_line("}");
                self.register_temp(res_tmp.clone(), res_ty);
                res_tmp
            }
            ExprKind::If {
                cond,
                then_block,
                else_block,
            } => {
                let res_ty = self.expr_type(expr);
                let res_c = self.cg.c_type(&res_ty);
                let res_tmp = self.fresh_tmp();
                self.emit_line(&format!(
                    "{} {} = {};",
                    res_c,
                    res_tmp,
                    self.cg.zero_init(&res_ty)
                ));
                let cond_c = self.emit_expr(cond);
                self.emit_line(&format!("if ({}) {{", cond_c));
                self.indent += 1;
                self.push_scope(false, None);
                let has_else = else_block.is_some();
                if has_else && res_ty != Type::Unit && res_ty != Type::Unknown {
                    self.emit_block_value(then_block, Some(&res_tmp), &res_ty);
                } else {
                    self.emit_block_stmts(then_block);
                }
                self.pop_and_drop_scope();
                self.indent -= 1;
                if let Some(eb) = else_block {
                    self.emit_line("} else {");
                    self.indent += 1;
                    self.push_scope(false, None);
                    if res_ty != Type::Unit && res_ty != Type::Unknown {
                        self.emit_block_value(eb, Some(&res_tmp), &res_ty);
                    } else {
                        self.emit_block_stmts(eb);
                    }
                    self.pop_and_drop_scope();
                    self.indent -= 1;
                }
                self.emit_line("}");
                if has_else {
                    self.register_temp(res_tmp.clone(), res_ty);
                }
                res_tmp
            }
            ExprKind::Match { scrutinee, arms } => {
                let res_ty = self.expr_type(expr);
                let res_c = self.cg.c_type(&res_ty);
                let res_tmp = self.fresh_tmp();
                self.emit_line(&format!(
                    "{} {} = {};",
                    res_c,
                    res_tmp,
                    self.cg.zero_init(&res_ty)
                ));

                let scrut_ty = self.expr_type(scrutinee);
                let scrut_c_ty = self.cg.c_type(&scrut_ty);
                let scrut_val = self.emit_expr(scrutinee);
                let scrut_tmp = self.fresh_tmp();
                self.emit_line(&format!("{} {} = {};", scrut_c_ty, scrut_tmp, scrut_val));

                for (idx, arm) in arms.iter().enumerate() {
                    let mut conds = Vec::new();
                    let mut bindings = Vec::new();
                    self.compile_pattern(
                        &arm.pattern,
                        &scrut_tmp,
                        &scrut_ty,
                        &mut conds,
                        &mut bindings,
                    );
                    let cond_str = if conds.is_empty() {
                        "true".to_string()
                    } else {
                        conds.join(" && ")
                    };
                    if idx == 0 {
                        self.emit_line(&format!("if ({}) {{", cond_str));
                    } else {
                        self.emit_line(&format!("}} else if ({}) {{", cond_str));
                    }
                    self.indent += 1;
                    self.push_scope(false, None);
                    for (bname, bexpr, bty) in bindings {
                        let cname = self.alloc_local_c_name(&bname);
                        let cty = self.cg.c_type(&bty);
                        let retained = self.cg.retain_expr(&bty, &bexpr);
                        self.emit_line(&format!("{} {} = {};", cty, cname, retained));
                        self.register_local(&bname, cname, bty);
                    }
                    self.push_temp_frame();
                    let body_val = self.emit_expr(&arm.body);
                    let arm_ty = self.cg.canonical_type(&self.expr_type(&arm.body));
                    let canon_res = self.cg.canonical_type(&res_ty);
                    if canon_res != Type::Unit && canon_res != Type::Unknown && arm_ty == canon_res {
                        let owned = self.take_or_retain(&body_val, &res_ty);
                        self.emit_line(&format!("{} = {};", res_tmp, owned));
                    } else {
                        self.emit_line(&format!("(void)({});", body_val));
                    }
                    self.pop_and_flush_temp_frame(None);
                    self.pop_and_drop_scope();
                    self.indent -= 1;
                }
                if !arms.is_empty() {
                    self.emit_line("}");
                }
                self.register_temp(res_tmp.clone(), res_ty);
                res_tmp
            }
            ExprKind::With { overrides, body } => {
                let res_ty = self.expr_type(expr);
                let res_c = self.cg.c_type(&res_ty);
                let res_tmp = self.fresh_tmp();
                self.emit_line(&format!(
                    "{} {} = {};",
                    res_c,
                    res_tmp,
                    self.cg.zero_init(&res_ty)
                ));

                self.emit_line("{");
                self.indent += 1;
                let created_local_ctx = !self.has_ctx;
                let saved_var = self.fresh_tmp();
                if created_local_ctx {
                    self.emit_line("MnCtx _local_ctx = {0};");
                    self.emit_line("MnCtx* _ctx = &_local_ctx;");
                    self.has_ctx = true;
                    self.with_stack.push(WithRestore {
                        saved_var: saved_var.clone(),
                        is_local_ctx: true,
                        loop_depth: self.loop_depth,
                    });
                } else {
                    self.emit_line(&format!("MnCtx {} = *_ctx;", saved_var));
                    self.with_stack.push(WithRestore {
                        saved_var: saved_var.clone(),
                        is_local_ctx: false,
                        loop_depth: self.loop_depth,
                    });
                }

                self.push_temp_frame();
                for ov in overrides {
                    self.emit_cap_override(ov);
                }
                self.pop_and_flush_temp_frame(None);

                self.push_scope(false, None);
                if res_ty != Type::Unit && res_ty != Type::Unknown {
                    self.emit_block_value(body, Some(&res_tmp), &res_ty);
                } else {
                    self.emit_block_stmts(body);
                }
                self.pop_and_drop_scope();

                if created_local_ctx {
                    self.emit_line("_mn_ctx_cleanup(_ctx);");
                    self.has_ctx = false;
                    self.with_stack.pop();
                } else {
                    self.emit_line(&format!("_mn_ctx_restore(_ctx, &{});", saved_var));
                    self.with_stack.pop();
                }

                self.indent -= 1;
                self.emit_line("}");
                self.register_temp(res_tmp.clone(), res_ty);
                res_tmp
            }
            ExprKind::Scope { body } => {
                let res_ty = self.expr_type(expr);
                let res_c = self.cg.c_type(&res_ty);
                let res_tmp = self.fresh_tmp();
                self.emit_line(&format!(
                    "{} {} = {};",
                    res_c,
                    res_tmp,
                    self.cg.zero_init(&res_ty)
                ));
                let scope_var = self.fresh_tmp();
                self.emit_line(&format!("MnScope {} = {{ NULL, 0, 0 }};", scope_var));
                self.emit_line("{");
                self.indent += 1;
                self.scope_stack.push(scope_var.clone());
                self.push_scope(false, Some(scope_var));
                if res_ty != Type::Unit && res_ty != Type::Unknown {
                    self.emit_block_value(body, Some(&res_tmp), &res_ty);
                } else {
                    self.emit_block_stmts(body);
                }
                self.pop_and_drop_scope();
                self.scope_stack.pop();
                self.indent -= 1;
                self.emit_line("}");
                self.register_temp(res_tmp.clone(), res_ty);
                res_tmp
            }
            ExprKind::Spawn { expr: inner } => self.emit_spawn(expr, inner),
            ExprKind::Block(block) => {
                let res_ty = self.expr_type(expr);
                let res_c = self.cg.c_type(&res_ty);
                let res_tmp = self.fresh_tmp();
                self.emit_line(&format!(
                    "{} {} = {};",
                    res_c,
                    res_tmp,
                    self.cg.zero_init(&res_ty)
                ));
                self.emit_line("{");
                self.indent += 1;
                self.push_scope(false, None);
                if res_ty != Type::Unit && res_ty != Type::Unknown {
                    self.emit_block_value(block, Some(&res_tmp), &res_ty);
                } else {
                    self.emit_block_stmts(block);
                }
                self.pop_and_drop_scope();
                self.indent -= 1;
                self.emit_line("}");
                self.register_temp(res_tmp.clone(), res_ty);
                res_tmp
            }
        }
    }

    fn emit_spawn(&mut self, outer: &Expr, inner: &Expr) -> String {
        let task_ty = match self.expr_type(outer) {
            Type::Task(t) => *t,
            _ => self.expr_type(inner),
        };
        let inner_ty = self.cg.canonical_type(&task_ty);
        let inner_id = self.cg.c_type_id(&inner_ty);
        let inner_c = self.cg.c_type(&inner_ty);

        let mut free_names = Vec::new();
        let mut seen_names = HashSet::new();
        collect_free_idents(inner, &mut seen_names, &mut free_names);

        let mut captures: Vec<(String, String, Type)> = Vec::new();
        for name in free_names {
            if let Some((cname, ty)) = self.lookup_local(&name) {
                let cty = self.cg.canonical_type(&ty);
                if !matches!(cty, Type::Task(_)) {
                    captures.push((name, cname, cty));
                }
            }
        }

        let sid = self.cg.next_spawn_id();
        let args_struct = format!("_MnSpawnArgs_{}", sid);
        let entry_fn = format!("_mn_spawn_entry_{}", sid);

        // Emit spawn struct + entry function into self.cg.spawn_buf
        let mut sdef = String::new();
        let _ = writeln!(sdef, "typedef struct {{");
        let _ = writeln!(sdef, "    _MnTaskCore_{}* core;", inner_id);
        let _ = writeln!(sdef, "    MnCtx ctx;");
        for (orig, _, cap_ty) in &captures {
            let ct = self.cg.c_type(cap_ty);
            let _ = writeln!(sdef, "    {} cap_{};", ct, sanitize_ident(orig));
        }
        let _ = writeln!(sdef, "}} {};\n", args_struct);

        let _ = writeln!(sdef, "static void* {}(void* _raw) {{", entry_fn);
        let _ = writeln!(sdef, "    {}* _a = ({}*)_raw;", args_struct, args_struct);
        let _ = writeln!(sdef, "    MnCtx* _ctx = &_a->ctx;");
        let _ = writeln!(sdef, "    (void)_ctx;");

        let child_sig = FnSig {
            name: format!("_spawn_{}", sid),
            type_params: Vec::new(),
            self_mode: None,
            params: Vec::new(),
            ret: inner_ty.clone(),
            err: None,
            uses: BTreeSet::new(),
        };
        let mut child = FnEmitter::new(
            self.cg,
            child_sig,
            true,
            Vec::new(),
            self.type_subst.clone(),
        );
        for (orig, _, cap_ty) in &captures {
            let cap_field = format!("_a->cap_{}", sanitize_ident(orig));
            child.register_param(orig, cap_field, cap_ty.clone(), false);
        }
        child.push_temp_frame();
        let val_c = child.emit_expr(inner);
        let owned_val = child.take_or_retain(&val_c, &inner_ty);
        child.emit_line(&format!("_a->core->result = {};", owned_val));
        child.pop_and_flush_temp_frame(None);
        for (orig, _, cap_ty) in &captures {
            if let Some(ds) = child.cg.drop_stmt(cap_ty, &format!("_a->cap_{}", sanitize_ident(orig))) {
                child.emit_line(&ds);
            }
        }
        child.emit_line("_mn_ctx_cleanup(&_a->ctx);");
        child.emit_line("free(_a);");
        child.emit_line("return NULL;");
        sdef.push_str(&child.finish());
        let _ = writeln!(sdef, "}}\n");
        self.cg.spawn_buf.push_str(&sdef);

        // Emit pthread launch at call site
        let core_var = self.fresh_tmp();
        let args_var = self.fresh_tmp();
        let task_var = self.fresh_tmp();
        self.emit_line(&format!(
            "_MnTaskCore_{0}* {1} = (_MnTaskCore_{0}*)calloc(1, sizeof(_MnTaskCore_{0}));",
            inner_id, core_var
        ));
        self.emit_line(&format!(
            "{0}* {1} = ({0}*)calloc(1, sizeof({0}));",
            args_struct, args_var
        ));
        self.emit_line(&format!("{}->core = {};", args_var, core_var));
        if self.has_ctx {
            self.emit_line(&format!("{}->ctx = *_ctx;", args_var));
            self.emit_line(&format!("_mn_ctx_retain(&{}->ctx);", args_var));
        }
        for (orig, cname, cap_ty) in &captures {
            let retained = self.cg.retain_expr(cap_ty, cname);
            self.emit_line(&format!(
                "{}->cap_{} = {};",
                args_var,
                sanitize_ident(orig),
                retained
            ));
        }
        self.emit_line(&format!(
            "pthread_create(&{}->thread, NULL, {}, {});",
            core_var, entry_fn, args_var
        ));
        if let Some(sc_var) = self.scope_stack.last().cloned() {
            self.emit_line(&format!(
                "_mn_scope_push(&{}, {}, _mn_task_cleanup_{});",
                sc_var, core_var, inner_id
            ));
        }
        let _ = inner_c;
        self.emit_line(&format!(
            "MnTask_{} {} = {{ {} }};",
            inner_id, task_var, core_var
        ));
        task_var
    }

    fn emit_cap_override(&mut self, ov: &CapOverride) {
        match (ov.cap.as_str(), ov.method.as_str()) {
            ("Clock", "fixed") if !ov.args.is_empty() => {
                let v = self.emit_expr(&ov.args[0]);
                self.emit_line("_ctx->clock_fixed = true;");
                self.emit_line(&format!("_ctx->fixed_time_ms = {};", v));
            }
            ("Rand", "seeded") if !ov.args.is_empty() => {
                let v = self.emit_expr(&ov.args[0]);
                self.emit_line("_ctx->rand_seeded = true;");
                self.emit_line(&format!("_ctx->rand_state = (uint64_t)({});", v));
                self.emit_line(
                    "if (_ctx->rand_state == 0) { _ctx->rand_state = 0x9e3779b97f4a7c15ULL; }",
                );
            }
            ("Env", "mock") if ov.args.len() >= 2 => {
                let k = self.emit_expr(&ov.args[0]);
                let v = self.emit_expr(&ov.args[1]);
                self.emit_line(&format!("_mn_ctx_set_env(_ctx, {}, {});", k, v));
            }
            ("Net", "mock") if ov.args.len() >= 2 => {
                let u = self.emit_expr(&ov.args[0]);
                let r = self.emit_expr(&ov.args[1]);
                self.emit_line(&format!("_mn_ctx_set_net_mock(_ctx, {}, {});", u, r));
            }
            _ => {}
        }
    }

    fn compile_pattern(
        &mut self,
        pat: &Pattern,
        val_expr: &str,
        ty: &Type,
        conds: &mut Vec<String>,
        bindings: &mut Vec<(String, String, Type)>,
    ) {
        let canon = self.cg.canonical_type(ty);
        match pat {
            Pattern::Wildcard(_) => {}
            Pattern::Ident(name, _) => {
                if name == "_" {
                    return;
                }
                if let Type::Option(_) = &canon {
                    if name == "None" {
                        conds.push(format!("!({}).is_some", val_expr));
                        return;
                    }
                }
                if let Type::Enum(ename) | Type::GenericEnum(ename, _) = &canon {
                    let variants = self.cg.enum_variants(&canon, false);
                    if variants
                        .iter()
                        .any(|v| v.name == *name && v.fields.is_empty())
                    {
                        let ct = self.cg.c_type(&canon);
                        let tag_suf = ct.strip_prefix("MnE_").unwrap_or(ename);
                        conds.push(format!(
                            "(({}).tag == MnTag_{}_{})",
                            val_expr,
                            tag_suf,
                            sanitize_ident(name)
                        ));
                        return;
                    }
                }
                if let Type::Error(ename) = &canon {
                    if self
                        .cg
                        .checked
                        .errors
                        .get(ename)
                        .is_some_and(|e| {
                            e.variants
                                .iter()
                                .any(|v| v.name == *name && v.fields.is_empty())
                        })
                    {
                        conds.push(format!(
                            "(({}).tag == MnErrTag_{}_{})",
                            val_expr,
                            sanitize_ident(ename),
                            sanitize_ident(name)
                        ));
                        return;
                    }
                }
                bindings.push((name.clone(), val_expr.to_string(), canon));
            }
            Pattern::Int(n, _) => {
                conds.push(format!("({} == {})", val_expr, c_int_lit(*n)));
            }
            Pattern::Bool(b, _) => {
                conds.push(format!(
                    "({} == {})",
                    val_expr,
                    if *b { "true" } else { "false" }
                ));
            }
            Pattern::Str(s, _) => {
                conds.push(format!("mn_str_eq({}, {})", val_expr, c_str_lit(s)));
            }
            Pattern::Variant {
                enum_name,
                variant_name,
                bindings: subpats,
                ..
            } => match &canon {
                Type::Option(inner) => {
                    if variant_name == "Some" {
                        conds.push(format!("({}).is_some", val_expr));
                        if let Some(p0) = subpats.first() {
                            self.compile_pattern(
                                p0,
                                &format!("({}).val", val_expr),
                                inner,
                                conds,
                                bindings,
                            );
                        }
                    } else if variant_name == "None" {
                        conds.push(format!("!({}).is_some", val_expr));
                    }
                }
                Type::Result(ok_ty, err_ty) => {
                    if variant_name == "Ok" {
                        conds.push(format!("!({}).is_err", val_expr));
                        if let Some(p0) = subpats.first() {
                            self.compile_pattern(
                                p0,
                                &format!("({}).val.ok", val_expr),
                                ok_ty,
                                conds,
                                bindings,
                            );
                        }
                    } else if variant_name == "Err" {
                        conds.push(format!("({}).is_err", val_expr));
                        if let Some(p0) = subpats.first() {
                            self.compile_pattern(
                                p0,
                                &format!("({}).val.err", val_expr),
                                err_ty,
                                conds,
                                bindings,
                            );
                        }
                    }
                }
                Type::Enum(ename) | Type::GenericEnum(ename, _) => {
                    let ct = self.cg.c_type(&canon);
                    let tag_suf = ct
                        .strip_prefix("MnE_")
                        .map(|s| s.to_string())
                        .unwrap_or_else(|| {
                            sanitize_ident(enum_name.as_deref().unwrap_or(ename.as_str()))
                        });
                    let s_vname = sanitize_ident(variant_name);
                    conds.push(format!("(({}).tag == MnTag_{}_{})", val_expr, tag_suf, s_vname));
                    let variants = self.cg.enum_variants(&canon, false);
                    if let Some(vinfo) = variants.iter().find(|v| v.name == *variant_name) {
                        for (idx, subpat) in subpats.iter().enumerate() {
                            if let Some((fname, fty)) = vinfo.fields.get(idx) {
                                let field_access = format!(
                                    "(({}).payload.{}.mn_f_{})",
                                    val_expr,
                                    s_vname,
                                    sanitize_ident(fname)
                                );
                                self.compile_pattern(subpat, &field_access, fty, conds, bindings);
                            }
                        }
                    }
                }
                Type::Error(ename) => {
                    let target_name = enum_name.as_deref().unwrap_or(ename.as_str());
                    let s_ename = sanitize_ident(target_name);
                    let s_vname = sanitize_ident(variant_name);
                    conds.push(format!(
                        "(({}).tag == MnErrTag_{}_{})",
                        val_expr, s_ename, s_vname
                    ));
                    if let Some(info) = self.cg.checked.errors.get(target_name).cloned() {
                        if let Some(vinfo) = info.variants.iter().find(|v| v.name == *variant_name) {
                            for (idx, subpat) in subpats.iter().enumerate() {
                                if let Some((fname, fty)) = vinfo.fields.get(idx) {
                                    let field_access = format!(
                                        "(({}).payload.{}.mn_f_{})",
                                        val_expr,
                                        s_vname,
                                        sanitize_ident(fname)
                                    );
                                    self.compile_pattern(
                                        subpat,
                                        &field_access,
                                        fty,
                                        conds,
                                        bindings,
                                    );
                                }
                            }
                        }
                    }
                }
                _ => {}
            },
        }
    }

    fn emit_eq_expr(&mut self, ty: &Type, a: &str, b: &str) -> String {
        let canon = self.cg.canonical_type(ty);
        match &canon {
            Type::Int
            | Type::Int32
            | Type::Byte
            | Type::Float
            | Type::Bool
            | Type::Unit
            | Type::Unknown
            | Type::TypeParam(_) => {
                format!("(({}) == ({}))", a, b)
            }
            Type::Str => format!("mn_str_eq({}, {})", a, b),
            Type::Option(inner) => {
                let ta = self.fresh_tmp();
                let tb = self.fresh_tmp();
                let ct = self.cg.c_type(&canon);
                self.emit_line(&format!("{} {} = {};", ct, ta, a));
                self.emit_line(&format!("{} {} = {};", ct, tb, b));
                let res = self.fresh_tmp();
                self.emit_line(&format!("bool {} = false;", res));
                self.emit_line(&format!("if ({}.is_some == {}.is_some) {{", ta, tb));
                self.indent += 1;
                self.emit_line(&format!("if (!{}.is_some) {{ {} = true; }} else {{", ta, res));
                self.indent += 1;
                let inner_eq =
                    self.emit_eq_expr(inner, &format!("{}.val", ta), &format!("{}.val", tb));
                self.emit_line(&format!("{} = {};", res, inner_eq));
                self.indent -= 1;
                self.emit_line("}");
                self.indent -= 1;
                self.emit_line("}");
                res
            }
            Type::List(inner) => {
                let ta = self.fresh_tmp();
                let tb = self.fresh_tmp();
                let ct = self.cg.c_type(&canon);
                self.emit_line(&format!("{} {} = {};", ct, ta, a));
                self.emit_line(&format!("{} {} = {};", ct, tb, b));
                let res = self.fresh_tmp();
                self.emit_line(&format!("bool {} = ({}.len == {}.len);", res, ta, tb));
                self.emit_line(&format!("if ({}) {{", res));
                self.indent += 1;
                let idx = self.fresh_tmp();
                self.emit_line(&format!("for (int64_t {0} = 0; {0} < {1}.len; {0}++) {{", idx, ta));
                self.indent += 1;
                let item_eq = self.emit_eq_expr(
                    inner,
                    &format!("{}.data[{}]", ta, idx),
                    &format!("{}.data[{}]", tb, idx),
                );
                self.emit_line(&format!("if (!({})) {{ {} = false; break; }}", item_eq, res));
                self.indent -= 1;
                self.emit_line("}");
                self.indent -= 1;
                self.emit_line("}");
                res
            }
            Type::Map(k, v) => {
                let ta = self.fresh_tmp();
                let tb = self.fresh_tmp();
                let ct = self.cg.c_type(&canon);
                let kid = self.cg.c_type_id(k);
                let vid = self.cg.c_type_id(v);
                self.emit_line(&format!("{} {} = {};", ct, ta, a));
                self.emit_line(&format!("{} {} = {};", ct, tb, b));
                let res = self.fresh_tmp();
                self.emit_line(&format!("bool {} = ({}.len == {}.len);", res, ta, tb));
                self.emit_line(&format!("if ({}) {{", res));
                self.indent += 1;
                let idx = self.fresh_tmp();
                self.emit_line(&format!("for (int64_t {0} = 0; {0} < {1}.cap; {0}++) {{", idx, ta));
                self.indent += 1;
                self.emit_line(&format!("if ({}.entries[{}].state == 1) {{", ta, idx));
                self.indent += 1;
                let got = self.fresh_tmp();
                self.emit_line(&format!(
                    "MnOpt_{} {} = mn_map_{}_{}_get({}, {}.entries[{}].key);",
                    vid, got, kid, vid, tb, ta, idx
                ));
                self.emit_line(&format!("if (!{}.is_some) {{ {} = false; break; }}", got, res));
                let veq = self.emit_eq_expr(
                    v,
                    &format!("{}.entries[{}].val", ta, idx),
                    &format!("{}.val", got),
                );
                if let Some(ds) = self.cg.drop_stmt(v, &format!("{}.val", got)) {
                    self.emit_line(&ds);
                }
                self.emit_line(&format!("if (!({})) {{ {} = false; break; }}", veq, res));
                self.indent -= 1;
                self.emit_line("}");
                self.indent -= 1;
                self.emit_line("}");
                self.indent -= 1;
                self.emit_line("}");
                res
            }
            Type::Set(inner) => {
                let ta = self.fresh_tmp();
                let tb = self.fresh_tmp();
                let ct = self.cg.c_type(&canon);
                let tid = self.cg.c_type_id(inner);
                self.emit_line(&format!("{} {} = {};", ct, ta, a));
                self.emit_line(&format!("{} {} = {};", ct, tb, b));
                let res = self.fresh_tmp();
                self.emit_line(&format!("bool {} = ({}.len == {}.len);", res, ta, tb));
                self.emit_line(&format!("if ({}) {{", res));
                self.indent += 1;
                let idx = self.fresh_tmp();
                self.emit_line(&format!("for (int64_t {0} = 0; {0} < {1}.cap; {0}++) {{", idx, ta));
                self.indent += 1;
                self.emit_line(&format!(
                    "if ({0}.entries[{1}].state == 1 && !mn_set_{2}_has({3}, {0}.entries[{1}].key)) {{ {4} = false; break; }}",
                    ta, idx, tid, tb, res
                ));
                self.indent -= 1;
                self.emit_line("}");
                self.indent -= 1;
                self.emit_line("}");
                res
            }
            Type::Struct(_) | Type::GenericStruct(_, _) => {
                let fields = self.cg.struct_fields(&canon);
                let ta = self.fresh_tmp();
                let tb = self.fresh_tmp();
                let ct = self.cg.c_type(&canon);
                self.emit_line(&format!("{} {} = {};", ct, ta, a));
                self.emit_line(&format!("{} {} = {};", ct, tb, b));
                if fields.is_empty() {
                    self.emit_line(&format!("(void){}; (void){};", ta, tb));
                }
                let res = self.fresh_tmp();
                self.emit_line(&format!("bool {} = true;", res));
                for (fname, fty) in &fields {
                    let sf = sanitize_ident(fname);
                    let feq = self.emit_eq_expr(
                        fty,
                        &format!("{}.mn_f_{}", ta, sf),
                        &format!("{}.mn_f_{}", tb, sf),
                    );
                    self.emit_line(&format!("if (!({})) {{ {} = false; }}", feq, res));
                }
                res
            }
            Type::Enum(_) | Type::GenericEnum(_, _) => {
                let variants = self.cg.enum_variants(&canon, false);
                let ct = self.cg.c_type(&canon);
                let sname = ct.strip_prefix("MnE_").unwrap_or(&ct).to_string();
                self.emit_enum_eq(&sname, &canon, &variants, false, a, b)
            }
            Type::Error(ename) => {
                let variants = self.cg.enum_variants(&canon, true);
                let sname = sanitize_ident(ename);
                self.emit_enum_eq(&sname, &canon, &variants, true, a, b)
            }
            Type::Result(ok_ty, err_ty) => {
                let ta = self.fresh_tmp();
                let tb = self.fresh_tmp();
                let ct = self.cg.c_type(&canon);
                self.emit_line(&format!("{} {} = {};", ct, ta, a));
                self.emit_line(&format!("{} {} = {};", ct, tb, b));
                let res = self.fresh_tmp();
                self.emit_line(&format!("bool {} = false;", res));
                self.emit_line(&format!("if ({}.is_err == {}.is_err) {{", ta, tb));
                self.indent += 1;
                self.emit_line(&format!("if (!{}.is_err) {{", ta));
                self.indent += 1;
                let ok_eq = self.emit_eq_expr(
                    ok_ty,
                    &format!("{}.val.ok", ta),
                    &format!("{}.val.ok", tb),
                );
                self.emit_line(&format!("{} = {};", res, ok_eq));
                self.indent -= 1;
                self.emit_line("} else {");
                self.indent += 1;
                let err_eq = self.emit_eq_expr(
                    err_ty,
                    &format!("{}.val.err", ta),
                    &format!("{}.val.err", tb),
                );
                self.emit_line(&format!("{} = {};", res, err_eq));
                self.indent -= 1;
                self.emit_line("}");
                self.indent -= 1;
                self.emit_line("}");
                res
            }
            Type::Task(_) => "false".to_string(),
            Type::Distinct(_) => unreachable!(),
        }
    }

    fn emit_enum_eq(
        &mut self,
        sname: &str,
        canon: &Type,
        variants: &[VariantInfo],
        is_error: bool,
        a: &str,
        b: &str,
    ) -> String {
        let ta = self.fresh_tmp();
        let tb = self.fresh_tmp();
        let ct = self.cg.c_type(canon);
        self.emit_line(&format!("{} {} = {};", ct, ta, a));
        self.emit_line(&format!("{} {} = {};", ct, tb, b));
        let res = self.fresh_tmp();
        self.emit_line(&format!("bool {} = ({}.tag == {}.tag);", res, ta, tb));
        let has_fields = variants.iter().any(|v| !v.fields.is_empty());
        if has_fields {
            let tag_prefix = if is_error { "MnErrTag" } else { "MnTag" };
            self.emit_line(&format!("if ({}) {{", res));
            self.indent += 1;
            self.emit_line(&format!("switch ({}.tag) {{", ta));
            for v in variants {
                if v.fields.is_empty() {
                    continue;
                }
                let vname = sanitize_ident(&v.name);
                self.emit_line(&format!("case {}_{}_{}:", tag_prefix, sname, vname));
                self.indent += 1;
                for (fname, fty) in &v.fields {
                    let sf = sanitize_ident(fname);
                    let feq = self.emit_eq_expr(
                        fty,
                        &format!("{}.payload.{}.mn_f_{}", ta, vname, sf),
                        &format!("{}.payload.{}.mn_f_{}", tb, vname, sf),
                    );
                    self.emit_line(&format!("if (!({})) {{ {} = false; }}", feq, res));
                }
                self.emit_line("break;");
                self.indent -= 1;
            }
            self.emit_line("default: break;");
            self.emit_line("}");
            self.indent -= 1;
            self.emit_line("}");
        }
        res
    }

    fn emit_binary(&mut self, op: BinOp, left: &Expr, right: &Expr) -> String {
        match op {
            BinOp::And => {
                let res = self.fresh_tmp();
                self.emit_line(&format!("bool {} = false;", res));
                let lc = self.emit_expr(left);
                self.emit_line(&format!("if ({}) {{", lc));
                self.indent += 1;
                self.push_temp_frame();
                let rc = self.emit_expr(right);
                self.emit_line(&format!("{} = {};", res, rc));
                self.pop_and_flush_temp_frame(None);
                self.indent -= 1;
                self.emit_line("}");
                res
            }
            BinOp::Or => {
                let res = self.fresh_tmp();
                self.emit_line(&format!("bool {} = true;", res));
                let lc = self.emit_expr(left);
                self.emit_line(&format!("if (!({})) {{", lc));
                self.indent += 1;
                self.push_temp_frame();
                let rc = self.emit_expr(right);
                self.emit_line(&format!("{} = {};", res, rc));
                self.pop_and_flush_temp_frame(None);
                self.indent -= 1;
                self.emit_line("}");
                res
            }
            BinOp::Add => {
                let lty = self.expr_type(left);
                let lc = self.emit_expr(left);
                let rc = self.emit_expr(right);
                if lty == Type::Str {
                    let tmp = self.fresh_tmp();
                    self.emit_line(&format!("MnStr {} = mn_str_concat({}, {});", tmp, lc, rc));
                    self.register_temp(tmp.clone(), Type::Str);
                    tmp
                } else {
                    format!("(({}) + ({}))", lc, rc)
                }
            }
            BinOp::Eq => {
                let lty = self.expr_type(left);
                let lc = self.emit_expr(left);
                let rc = self.emit_expr(right);
                self.emit_eq_expr(&lty, &lc, &rc)
            }
            BinOp::Neq => {
                let lty = self.expr_type(left);
                let lc = self.emit_expr(left);
                let rc = self.emit_expr(right);
                let eq = self.emit_eq_expr(&lty, &lc, &rc);
                format!("(!({}))", eq)
            }
            _ => {
                let lc = self.emit_expr(left);
                let rc = self.emit_expr(right);
                format!("(({}) {} ({}))", lc, binop_c(op), rc)
            }
        }
    }

    fn emit_fallible_value(&mut self, inner: &Expr) -> (String, Type, Type, bool) {
        if let ExprKind::Call {
            callee,
            type_args,
            args,
        } = &inner.kind
        {
            if let Some((tname, mname)) = self
                .cg
                .checked
                .method_targets
                .get(&(inner.span.start, inner.span.end))
                .or_else(|| {
                    self.cg
                        .checked
                        .method_targets
                        .get(&(callee.span.start, callee.span.end))
                })
                .cloned()
            {
                if let Some(sig) = self.cg.checked.methods.get(&(tname.clone(), mname.clone())).cloned() {
                    if let Some(err_ty) = sig.err.clone() {
                        if let ExprKind::Field { base, .. } = &callee.kind {
                            let call_str = self.emit_method_call(inner, base, &tname, &mname, type_args, args, &sig);
                            let ret_ty = self.cg.canonical_type(&self.subst_type(&sig.ret));
                            let err_canon = self.cg.canonical_type(&self.subst_type(&err_ty));
                            return (call_str, ret_ty, err_canon, true);
                        }
                    }
                }
            }
            if let ExprKind::Ident(fname) = &callee.kind {
                if let Some(sig) = self.cg.checked.functions.get(fname).cloned() {
                    if let Some(err_ty) = sig.err.clone() {
                        let gargs = self.generic_call_args(inner);
                        let (sub_sig, _) = self.subst_fn_sig(&sig, &gargs);
                        let ret_ty = self.cg.canonical_type(&sub_sig.ret);
                        let err_canon = self.cg.canonical_type(sub_sig.err.as_ref().unwrap_or(&err_ty));
                        let raw_call = self.emit_user_call(&sub_sig, &gargs, args);
                        return (raw_call, ret_ty, err_canon, true);
                    }
                }
            }
        }
        let ty = self.expr_type(inner);
        let val = self.emit_expr(inner);
        match ty {
            Type::Result(ok, err) => {
                // Steal val from temp_frames so try/catch manages ownership of ok/err directly
                self.steal_temp(&val);
                (val, *ok, *err, false)
            }
            other => {
                self.steal_temp(&val);
                let err_ty = self
                    .node_error(inner.span)
                    .map(|e| self.cg.canonical_type(&e))
                    .unwrap_or(Type::Str);
                (val, other, err_ty, false)
            }
        }
    }

    fn emit_try(&mut self, outer: &Expr, inner: &Expr) -> String {
        let (raw_val, ok_ty, err_ty, is_try) = self.emit_fallible_value(inner);
        let box_c_ty = if is_try {
            self.cg.c_try_type(&ok_ty, &err_ty)
        } else {
            self.cg
                .c_type(&Type::Result(Box::new(ok_ty.clone()), Box::new(err_ty.clone())))
        };
        let box_tmp = self.fresh_tmp();
        self.emit_line(&format!("{} {} = {};", box_c_ty, box_tmp, raw_val));
        self.emit_line(&format!("if ({}.is_err) {{", box_tmp));
        self.indent += 1;
        let fn_ret = self.cg.canonical_type(&self.sig.ret);
        let fn_err = self
            .sig
            .err
            .clone()
            .map(|e| self.subst_type(&e))
            .unwrap_or_else(|| err_ty.clone());
        let fn_try_c = self.cg.c_try_type(&fn_ret, &fn_err);
        let ret_tmp = self.fresh_tmp();
        self.emit_line(&format!("{} {} = {{0}};", fn_try_c, ret_tmp));
        self.emit_line(&format!("{}.is_err = true;", ret_tmp));
        self.emit_line(&format!("{}.val.err = {}.val.err;", ret_tmp, box_tmp));
        self.flush_all_temp_frames(None);
        self.emit_restore_with_all();
        self.emit_drop_all_scopes(None);
        self.emit_line(&format!("return {};", ret_tmp));
        self.indent -= 1;
        self.emit_line("}");

        let _ = outer;
        let ok_c = self.cg.c_type(&ok_ty);
        let ok_tmp = self.fresh_tmp();
        self.emit_line(&format!("{} {} = {}.val.ok;", ok_c, ok_tmp, box_tmp));
        self.register_temp(ok_tmp.clone(), ok_ty);
        ok_tmp
    }

    fn emit_catch(&mut self, outer: &Expr, inner: &Expr, err_var: &str, handler: &Block) -> String {
        let (raw_val, ok_ty, err_ty, is_try) = self.emit_fallible_value(inner);
        let box_c_ty = if is_try {
            self.cg.c_try_type(&ok_ty, &err_ty)
        } else {
            self.cg
                .c_type(&Type::Result(Box::new(ok_ty.clone()), Box::new(err_ty.clone())))
        };
        let box_tmp = self.fresh_tmp();
        self.emit_line(&format!("{} {} = {};", box_c_ty, box_tmp, raw_val));

        let res_ty = match self.expr_type(outer) {
            Type::Unknown => ok_ty.clone(),
            t => t,
        };
        let res_c = self.cg.c_type(&res_ty);
        let res_tmp = self.fresh_tmp();
        self.emit_line(&format!(
            "{} {} = {};",
            res_c,
            res_tmp,
            self.cg.zero_init(&res_ty)
        ));

        self.emit_line(&format!("if (!{}.is_err) {{", box_tmp));
        self.indent += 1;
        let canon_res = self.cg.canonical_type(&res_ty);
        if canon_res != Type::Unit && canon_res != Type::Unknown {
            // Move ok value from box_tmp
            self.emit_line(&format!("{} = {}.val.ok;", res_tmp, box_tmp));
        } else if let Some(ds) = self.cg.drop_stmt(&ok_ty, &format!("{}.val.ok", box_tmp)) {
            self.emit_line(&ds);
        }
        self.indent -= 1;
        self.emit_line("} else {");
        self.indent += 1;
        self.push_scope(false, None);
        if err_var != "_" {
            let err_c_ty = self.cg.c_type(&err_ty);
            let err_cname = self.alloc_local_c_name(err_var);
            // Move err value from box_tmp into local err_cname
            self.emit_line(&format!("{} {} = {}.val.err;", err_c_ty, err_cname, box_tmp));
            self.register_local(err_var, err_cname, err_ty);
        } else if let Some(ds) = self.cg.drop_stmt(&err_ty, &format!("{}.val.err", box_tmp)) {
            self.emit_line(&ds);
        }
        if res_ty != Type::Unit && res_ty != Type::Unknown {
            self.emit_block_value(handler, Some(&res_tmp), &res_ty);
        } else {
            self.emit_block_stmts(handler);
        }
        self.pop_and_drop_scope();
        self.indent -= 1;
        self.emit_line("}");
        self.register_temp(res_tmp.clone(), res_ty);
        res_tmp
    }

    fn subst_fn_sig(&self, sig: &FnSig, gargs: &[Type]) -> (FnSig, HashMap<String, Type>) {
        if gargs.is_empty() || sig.type_params.is_empty() {
            let mut s = sig.clone();
            s.params = s
                .params
                .iter()
                .map(|(n, t)| (n.clone(), self.subst_type(t)))
                .collect();
            s.ret = self.subst_type(&s.ret);
            s.err = s.err.as_ref().map(|e| self.subst_type(e));
            return (s, HashMap::new());
        }
        let subst: HashMap<String, Type> = sig
            .type_params
            .iter()
            .zip(gargs.iter())
            .map(|((tp, _), a)| (tp.clone(), a.clone()))
            .collect();
        let s = FnSig {
            name: sig.name.clone(),
            type_params: Vec::new(),
            self_mode: sig.self_mode,
            params: sig
                .params
                .iter()
                .map(|(n, t)| (n.clone(), Codegen::subst_type_with(t, &subst)))
                .collect(),
            ret: Codegen::subst_type_with(&sig.ret, &subst),
            err: sig.err.as_ref().map(|e| Codegen::subst_type_with(e, &subst)),
            uses: sig.uses.clone(),
        };
        (s, subst)
    }

    fn emit_user_call(&mut self, sig: &FnSig, gargs: &[Type], args: &[Expr]) -> String {
        let mut call_args = Vec::new();
        if !sig.uses.is_empty() {
            call_args.push("_ctx".to_string());
        }
        for arg in args {
            let val_c = self.emit_expr(arg);
            call_args.push(val_c);
        }
        let cname = self.cg.mono_fn_c_name(&sig.name, gargs);
        format!("{}({})", cname, call_args.join(", "))
    }

    fn emit_method_call(
        &mut self,
        call_expr: &Expr,
        base: &Expr,
        type_name: &str,
        method_name: &str,
        _type_args: &[TypeExpr],
        args: &[Expr],
        sig: &FnSig,
    ) -> String {
        let mut margs = Vec::new();
        let bty_raw = self.raw_expr_type(base);
        let bty = self.cg.canonical_type(&bty_raw);
        if let Type::GenericStruct(_, ga) | Type::GenericEnum(_, ga) = &bty {
            margs.extend(ga.iter().cloned());
        } else {
            let rty = self.expr_type(call_expr);
            if let Type::GenericStruct(rn, ga) | Type::GenericEnum(rn, ga) = &rty {
                if rn == type_name {
                    margs.extend(ga.iter().cloned());
                }
            }
        }
        let gargs = self.generic_call_args(call_expr);
        for ga in gargs {
            if !margs.contains(&ga) {
                margs.push(ga);
            }
        }

        let mut call_args = Vec::new();
        if !sig.uses.is_empty() {
            call_args.push("_ctx".to_string());
        }
        match sig.self_mode {
            Some(SelfMode::Mut) => {
                if self.is_lvalue(base) {
                    let lval = self.emit_lvalue(base);
                    call_args.push(format!("&({})", lval));
                } else {
                    let bval = self.emit_expr(base);
                    let owned_b = self.take_or_retain(&bval, &bty);
                    let btmp = self.fresh_tmp();
                    let bct = self.cg.c_type(&bty);
                    self.emit_line(&format!("{} {} = {};", bct, btmp, owned_b));
                    self.register_temp(btmp.clone(), bty);
                    call_args.push(format!("&{}", btmp));
                }
            }
            Some(SelfMode::Borrow) => {
                let bval = self.emit_expr(base);
                call_args.push(bval);
            }
            None => {}
        }
        for arg in args {
            call_args.push(self.emit_expr(arg));
        }

        let cname = self.cg.method_c_name(type_name, method_name, &margs);
        format!("{}({})", cname, call_args.join(", "))
    }

    fn wrap_call_result(&mut self, call_c: String, ret_ty: &Type, err_ty: Option<&Type>) -> String {
        if let Some(et) = err_ty {
            let try_c = self.cg.c_try_type(ret_ty, et);
            let tmp = self.fresh_tmp();
            self.emit_line(&format!("{} {} = {};", try_c, tmp, call_c));
            // Usually unwrapped by ? or catch; if ignored/used directly as Result, convert or register
            let res_ty = Type::Result(Box::new(ret_ty.clone()), Box::new(et.clone()));
            let res_c = self.cg.c_type(&res_ty);
            let rtmp = self.fresh_tmp();
            self.emit_line(&format!("{} {} = {{0}};", res_c, rtmp));
            self.emit_line(&format!("{}.is_err = {}.is_err;", rtmp, tmp));
            self.emit_line(&format!(
                "if (!{0}.is_err) {{ {0}.val.ok = {1}.val.ok; }} else {{ {0}.val.err = {1}.val.err; }}",
                rtmp, tmp
            ));
            self.register_temp(rtmp.clone(), res_ty);
            rtmp
        } else {
            let canon = self.cg.canonical_type(ret_ty);
            if self.cg.type_needs_drop(&canon) {
                let ct = self.cg.c_type(&canon);
                let tmp = self.fresh_tmp();
                self.emit_line(&format!("{} {} = {};", ct, tmp, call_c));
                self.register_temp(tmp.clone(), canon);
                tmp
            } else {
                call_c
            }
        }
    }

    fn emit_call(
        &mut self,
        call_expr: &Expr,
        callee: &Expr,
        type_args: &[TypeExpr],
        args: &[Expr],
    ) -> String {
        match &callee.kind {
            ExprKind::Ident(name) => {
                if name == "assert" && args.len() == 1 {
                    let cond = self.emit_expr(&args[0]);
                    self.emit_line(&format!(
                        "if (!({})) {{ _mn_fail_runtime(\"assertion failed\"); }}",
                        cond
                    ));
                    return "((uint8_t)0)".to_string();
                }
                if name == "assert_eq" && args.len() == 2 {
                    let ty = self.expr_type(&args[0]);
                    let a_c = self.emit_expr(&args[0]);
                    let b_c = self.emit_expr(&args[1]);
                    let eq = self.emit_eq_expr(&ty, &a_c, &b_c);
                    self.emit_line(&format!(
                        "if (!({})) {{ _mn_fail_runtime(\"assert_eq failed\"); }}",
                        eq
                    ));
                    return "((uint8_t)0)".to_string();
                }
                if name == "Int32" && args.len() == 1 {
                    let a = self.emit_expr(&args[0]);
                    return format!("((int32_t)({}))", a);
                }
                if name == "Byte" && args.len() == 1 {
                    let a = self.emit_expr(&args[0]);
                    return format!("((uint8_t)({}))", a);
                }
                if self.cg.checked.type_aliases.contains_key(name) && args.len() == 1 {
                    return self.emit_expr(&args[0]);
                }
                if name == "Some" && args.len() == 1 {
                    let opt_ty = self.expr_type(call_expr);
                    let inner_ty = match &opt_ty {
                        Type::Option(inner) => (**inner).clone(),
                        _ => self.expr_type(&args[0]),
                    };
                    let val_c = self.emit_expr(&args[0]);
                    let owned = self.take_or_retain(&val_c, &inner_ty);
                    let tmp = self.fresh_tmp();
                    let full_opt = Type::Option(Box::new(inner_ty));
                    let opt_c = self.cg.c_type(&full_opt);
                    self.emit_line(&format!("{} {} = {{0}};", opt_c, tmp));
                    self.emit_line(&format!("{}.is_some = true;", tmp));
                    self.emit_line(&format!("{}.val = {};", tmp, owned));
                    self.register_temp(tmp.clone(), full_opt);
                    return tmp;
                }
                if (name == "Ok" || name == "Err") && args.len() == 1 {
                    let res_ty = self.expr_type(call_expr);
                    let val_c = self.emit_expr(&args[0]);
                    let res_c = self.cg.c_type(&res_ty);
                    let tmp = self.fresh_tmp();
                    self.emit_line(&format!("{} {} = {{0}};", res_c, tmp));
                    if name == "Ok" {
                        let ok_ty = match &res_ty {
                            Type::Result(ok, _) => (**ok).clone(),
                            _ => self.expr_type(&args[0]),
                        };
                        let owned = self.take_or_retain(&val_c, &ok_ty);
                        self.emit_line(&format!("{}.is_err = false;", tmp));
                        self.emit_line(&format!("{}.val.ok = {};", tmp, owned));
                    } else {
                        let err_ty = match &res_ty {
                            Type::Result(_, err) => (**err).clone(),
                            _ => self.expr_type(&args[0]),
                        };
                        let owned = self.take_or_retain(&val_c, &err_ty);
                        self.emit_line(&format!("{}.is_err = true;", tmp));
                        self.emit_line(&format!("{}.val.err = {};", tmp, owned));
                    }
                    self.register_temp(tmp.clone(), res_ty);
                    return tmp;
                }
                if let Some(sig) = self.cg.checked.functions.get(name).cloned() {
                    let gargs = self.generic_call_args(call_expr);
                    let (sub_sig, _) = self.subst_fn_sig(&sig, &gargs);
                    let call_c = self.emit_user_call(&sub_sig, &gargs, args);
                    return self.wrap_call_result(call_c, &sub_sig.ret, sub_sig.err.as_ref());
                }
                let call_ty = self.expr_type(call_expr);
                if matches!(call_ty, Type::Enum(_) | Type::GenericEnum(_, _)) {
                    return self.emit_variant_construct(&call_ty, name, false, args);
                }
                if matches!(call_ty, Type::Error(_)) {
                    return self.emit_variant_construct(&call_ty, name, true, args);
                }
                let mut evaled = Vec::new();
                for a in args {
                    evaled.push(self.emit_expr(a));
                }
                let gargs = self.generic_call_args(call_expr);
                let cname = self.cg.mono_fn_c_name(name, &gargs);
                format!("{}({})", cname, evaled.join(", "))
            }
            ExprKind::Field { base, name: method } => {
                // 1. Check checked.method_targets (static dispatch for impl & trait)
                if let Some((tname, mname)) = self
                    .cg
                    .checked
                    .method_targets
                    .get(&(call_expr.span.start, call_expr.span.end))
                    .or_else(|| {
                        self.cg
                            .checked
                            .method_targets
                            .get(&(callee.span.start, callee.span.end))
                    })
                    .cloned()
                {
                    if let Some(sig) = self
                        .cg
                        .checked
                        .methods
                        .get(&(tname.clone(), mname.clone()))
                        .cloned()
                    {
                        let call_c = self.emit_method_call(
                            call_expr, base, &tname, &mname, type_args, args, &sig,
                        );
                        let ret_ty = self.expr_type(call_expr);
                        let err_ty = sig.err.as_ref().map(|e| self.subst_type(e));
                        return self.wrap_call_result(call_c, &ret_ty, err_ty.as_ref());
                    }
                }

                // 2. Built-in namespace / static calls
                if let ExprKind::Ident(obj) = &base.kind {
                    if self.lookup_local(obj).is_none() {
                        match (obj.as_str(), method.as_str()) {
                            ("Io", "println") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("mn_io_println(_ctx, {})", a);
                            }
                            ("Io", "print") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("mn_io_print(_ctx, {})", a);
                            }
                            ("Io", "eprintln") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("mn_io_eprintln(_ctx, {})", a);
                            }
                            ("Clock", "now_ms") if args.is_empty() => {
                                return "mn_clock_now_ms(_ctx)".to_string();
                            }
                            ("Env", "get") if args.len() == 1 => {
                                let k = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!("MnOpt_MnStr {} = mn_env_get(_ctx, {});", tmp, k));
                                self.register_temp(tmp.clone(), Type::Option(Box::new(Type::Str)));
                                return tmp;
                            }
                            ("Env", "args") if args.is_empty() => {
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!("MnList_MnStr {} = mn_env_args(_ctx);", tmp));
                                self.register_temp(tmp.clone(), Type::List(Box::new(Type::Str)));
                                return tmp;
                            }
                            ("Fs", "read_to_str") if args.len() == 1 => {
                                let p = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "MnRes_MnStr_MnStr {} = mn_fs_read_to_str(_ctx, {});",
                                    tmp, p
                                ));
                                self.register_temp(
                                    tmp.clone(),
                                    Type::Result(Box::new(Type::Str), Box::new(Type::Str)),
                                );
                                return tmp;
                            }
                            ("Fs", "write_str") if args.len() == 2 => {
                                let p = self.emit_expr(&args[0]);
                                let c = self.emit_expr(&args[1]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "MnRes_uint8_t_MnStr {} = mn_fs_write_str(_ctx, {}, {});",
                                    tmp, p, c
                                ));
                                self.register_temp(
                                    tmp.clone(),
                                    Type::Result(Box::new(Type::Unit), Box::new(Type::Str)),
                                );
                                return tmp;
                            }
                            ("Fs", "exists") if args.len() == 1 => {
                                let p = self.emit_expr(&args[0]);
                                return format!("mn_fs_exists(_ctx, {})", p);
                            }
                            ("Rand", "int") if args.len() == 2 => {
                                let lo = self.emit_expr(&args[0]);
                                let hi = self.emit_expr(&args[1]);
                                return format!("mn_rand_int(_ctx, {}, {})", lo, hi);
                            }
                            ("Net", "http_get") if args.len() == 1 => {
                                let u = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "MnRes_MnStr_MnStr {} = mn_net_http_get(_ctx, {});",
                                    tmp, u
                                ));
                                self.register_temp(
                                    tmp.clone(),
                                    Type::Result(Box::new(Type::Str), Box::new(Type::Str)),
                                );
                                return tmp;
                            }
                            ("Net", "http_post") if args.len() == 2 => {
                                let u = self.emit_expr(&args[0]);
                                let b = self.emit_expr(&args[1]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "MnRes_MnStr_MnStr {} = mn_net_http_post(_ctx, {}, {});",
                                    tmp, u, b
                                ));
                                self.register_temp(
                                    tmp.clone(),
                                    Type::Result(Box::new(Type::Str), Box::new(Type::Str)),
                                );
                                return tmp;
                            }
                            ("Json", "encode") if args.len() == 1 => {
                                let v = self.emit_expr(&args[0]);
                                let vty = self.raw_expr_type(&args[0]);
                                let jid = self.cg.json_type_id(&vty);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "MnStr {} = mn_json_encode_{}({});",
                                    tmp, jid, v
                                ));
                                self.register_temp(tmp.clone(), Type::Str);
                                return tmp;
                            }
                            ("Json", "decode") if args.len() == 1 => {
                                let raw = self.emit_expr(&args[0]);
                                let target_ty = match self.raw_node_type(call_expr.span) {
                                    Some(Type::Result(ok, _)) => *ok,
                                    _ => self
                                        .generic_call_args(call_expr)
                                        .into_iter()
                                        .next()
                                        .or_else(|| {
                                            type_args.first().map(|te| {
                                                self.cg.resolve_type_expr_with(te, &self.type_subst)
                                            })
                                        })
                                        .unwrap_or(Type::Str),
                                };
                                let jid = self.cg.json_type_id(&target_ty);
                                let res_ty = Type::Result(
                                    Box::new(self.cg.canonical_type(&target_ty)),
                                    Box::new(Type::Str),
                                );
                                let res_c = self.cg.c_type(&res_ty);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "{} {} = mn_json_decode_{}({});",
                                    res_c, tmp, jid, raw
                                ));
                                self.register_temp(tmp.clone(), res_ty);
                                return tmp;
                            }
                            ("Int", "to_str") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!("MnStr {} = mn_int_to_str({});", tmp, a));
                                self.register_temp(tmp.clone(), Type::Str);
                                return tmp;
                            }
                            ("Int", "div") if args.len() == 2 => {
                                let a = self.emit_expr(&args[0]);
                                let b = self.emit_expr(&args[1]);
                                return format!("mn_int_div({}, {})", a, b);
                            }
                            ("Int", "parse") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "MnRes_int64_t_MnStr {} = mn_int_parse({});",
                                    tmp, a
                                ));
                                self.register_temp(
                                    tmp.clone(),
                                    Type::Result(Box::new(Type::Int), Box::new(Type::Str)),
                                );
                                return tmp;
                            }
                            ("Int", "abs") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!("int64_t {} = {};", tmp, a));
                                return format!("({} < 0 ? -{} : {})", tmp, tmp, tmp);
                            }
                            ("Int32", "from_int") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                if matches!(self.raw_node_type(call_expr.span), Some(Type::Option(_))) {
                                    let itmp = self.fresh_tmp();
                                    let otmp = self.fresh_tmp();
                                    self.emit_line(&format!("int64_t {} = {};", itmp, a));
                                    self.emit_line(&format!("MnOpt_int32_t {} = {{0}};", otmp));
                                    self.emit_line(&format!(
                                        "if ({0} >= INT32_MIN && {0} <= INT32_MAX) {{ {1}.is_some = true; {1}.val = (int32_t){0}; }}",
                                        itmp, otmp
                                    ));
                                    return otmp;
                                }
                                return format!("((int32_t)({}))", a);
                            }
                            ("Int32", "to_int") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("((int64_t)({}))", a);
                            }
                            ("Int32", "to_str") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!("MnStr {} = mn_int32_to_str({});", tmp, a));
                                self.register_temp(tmp.clone(), Type::Str);
                                return tmp;
                            }
                            ("Int32", "parse") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "MnRes_int32_t_MnStr {} = mn_int32_parse({});",
                                    tmp, a
                                ));
                                self.register_temp(
                                    tmp.clone(),
                                    Type::Result(Box::new(Type::Int32), Box::new(Type::Str)),
                                );
                                return tmp;
                            }
                            ("Byte", "from_int") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                if matches!(self.raw_node_type(call_expr.span), Some(Type::Option(_))) {
                                    let itmp = self.fresh_tmp();
                                    let otmp = self.fresh_tmp();
                                    self.emit_line(&format!("int64_t {} = {};", itmp, a));
                                    self.emit_line(&format!("MnOpt_uint8_t {} = {{0}};", otmp));
                                    self.emit_line(&format!(
                                        "if ({0} >= 0 && {0} <= 255) {{ {1}.is_some = true; {1}.val = (uint8_t){0}; }}",
                                        itmp, otmp
                                    ));
                                    return otmp;
                                }
                                return format!("((uint8_t)({}))", a);
                            }
                            ("Byte", "to_int") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("((int64_t)({}))", a);
                            }
                            ("Byte", "to_str") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!("MnStr {} = mn_byte_to_str({});", tmp, a));
                                self.register_temp(tmp.clone(), Type::Str);
                                return tmp;
                            }
                            ("Float", "from_int") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("((double)({}))", a);
                            }
                            ("Float", "to_str") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!("MnStr {} = mn_float_to_str({});", tmp, a));
                                self.register_temp(tmp.clone(), Type::Str);
                                return tmp;
                            }
                            ("Bool", "to_str") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("mn_bool_to_str({})", a);
                            }
                            ("Str", "len") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("mn_str_len({})", a);
                            }
                            ("Str", "concat") if args.len() == 2 => {
                                let a = self.emit_expr(&args[0]);
                                let b = self.emit_expr(&args[1]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!("MnStr {} = mn_str_concat({}, {});", tmp, a, b));
                                self.register_temp(tmp.clone(), Type::Str);
                                return tmp;
                            }
                            ("Str", "eq") if args.len() == 2 => {
                                let a = self.emit_expr(&args[0]);
                                let b = self.emit_expr(&args[1]);
                                return format!("mn_str_eq({}, {})", a, b);
                            }
                            ("Str", "contains") if args.len() == 2 => {
                                let a = self.emit_expr(&args[0]);
                                let b = self.emit_expr(&args[1]);
                                return format!("mn_str_contains({}, {})", a, b);
                            }
                            ("Str", "trim") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!("MnStr {} = mn_str_trim({});", tmp, a));
                                self.register_temp(tmp.clone(), Type::Str);
                                return tmp;
                            }
                            ("Str", "lines") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!("MnList_MnStr {} = mn_str_lines({});", tmp, a));
                                self.register_temp(tmp.clone(), Type::List(Box::new(Type::Str)));
                                return tmp;
                            }
                            ("Str", "split") if args.len() == 2 => {
                                let a = self.emit_expr(&args[0]);
                                let b = self.emit_expr(&args[1]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "MnList_MnStr {} = mn_str_split({}, {});",
                                    tmp, a, b
                                ));
                                self.register_temp(tmp.clone(), Type::List(Box::new(Type::Str)));
                                return tmp;
                            }
                            ("Str", "starts_with") if args.len() == 2 => {
                                let a = self.emit_expr(&args[0]);
                                let b = self.emit_expr(&args[1]);
                                return format!("mn_str_starts_with({}, {})", a, b);
                            }
                            ("Str", "replace") if args.len() == 3 => {
                                let a = self.emit_expr(&args[0]);
                                let b = self.emit_expr(&args[1]);
                                let c = self.emit_expr(&args[2]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "MnStr {} = mn_str_replace({}, {}, {});",
                                    tmp, a, b, c
                                ));
                                self.register_temp(tmp.clone(), Type::Str);
                                return tmp;
                            }
                            ("List", "new") if args.is_empty() => {
                                let ty = self.expr_type(call_expr);
                                if let Type::List(inner) = &ty {
                                    let tmp = self.fresh_tmp();
                                    let ct = self.cg.c_type(&ty);
                                    self.emit_line(&format!(
                                        "{} {} = mn_list_{}_new();",
                                        ct,
                                        tmp,
                                        self.cg.c_type_id(inner)
                                    ));
                                    self.register_temp(tmp.clone(), ty);
                                    return tmp;
                                }
                            }
                            ("Map", "new") if args.is_empty() => {
                                let ty = self.expr_type(call_expr);
                                if let Type::Map(k, v) = &ty {
                                    let tmp = self.fresh_tmp();
                                    let ct = self.cg.c_type(&ty);
                                    self.emit_line(&format!(
                                        "{} {} = mn_map_{}_{}_new();",
                                        ct,
                                        tmp,
                                        self.cg.c_type_id(k),
                                        self.cg.c_type_id(v)
                                    ));
                                    self.register_temp(tmp.clone(), ty);
                                    return tmp;
                                }
                            }
                            ("Set", "new") if args.is_empty() => {
                                let ty = self.expr_type(call_expr);
                                if let Type::Set(inner) = &ty {
                                    let tmp = self.fresh_tmp();
                                    let ct = self.cg.c_type(&ty);
                                    self.emit_line(&format!(
                                        "{} {} = mn_set_{}_new();",
                                        ct,
                                        tmp,
                                        self.cg.c_type_id(inner)
                                    ));
                                    self.register_temp(tmp.clone(), ty);
                                    return tmp;
                                }
                            }
                            ("Option", "Some") if args.len() == 1 => {
                                let opt_ty = self.expr_type(call_expr);
                                let inner_ty = match &opt_ty {
                                    Type::Option(inner) => (**inner).clone(),
                                    _ => self.expr_type(&args[0]),
                                };
                                let val_c = self.emit_expr(&args[0]);
                                let owned = self.take_or_retain(&val_c, &inner_ty);
                                let tmp = self.fresh_tmp();
                                let full_opt = Type::Option(Box::new(inner_ty));
                                let opt_c = self.cg.c_type(&full_opt);
                                self.emit_line(&format!("{} {} = {{0}};", opt_c, tmp));
                                self.emit_line(&format!("{}.is_some = true;", tmp));
                                self.emit_line(&format!("{}.val = {};", tmp, owned));
                                self.register_temp(tmp.clone(), full_opt);
                                return tmp;
                            }
                            ("Result", "Ok") | ("Result", "Err") if args.len() == 1 => {
                                let res_ty = self.expr_type(call_expr);
                                let val_c = self.emit_expr(&args[0]);
                                let res_c = self.cg.c_type(&res_ty);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!("{} {} = {{0}};", res_c, tmp));
                                if method == "Ok" {
                                    let ok_ty = match &res_ty {
                                        Type::Result(ok, _) => (**ok).clone(),
                                        _ => self.expr_type(&args[0]),
                                    };
                                    let owned = self.take_or_retain(&val_c, &ok_ty);
                                    self.emit_line(&format!("{}.is_err = false;", tmp));
                                    self.emit_line(&format!("{}.val.ok = {};", tmp, owned));
                                } else {
                                    let err_ty = match &res_ty {
                                        Type::Result(_, err) => (**err).clone(),
                                        _ => self.expr_type(&args[0]),
                                    };
                                    let owned = self.take_or_retain(&val_c, &err_ty);
                                    self.emit_line(&format!("{}.is_err = true;", tmp));
                                    self.emit_line(&format!("{}.val.err = {};", tmp, owned));
                                }
                                self.register_temp(tmp.clone(), res_ty);
                                return tmp;
                            }
                            _ => {}
                        }
                        if self.cg.checked.type_aliases.contains_key(obj)
                            && method == "parse"
                            && args.len() == 1
                        {
                            let a = self.emit_expr(&args[0]);
                            let res_ty = self.expr_type(call_expr);
                            let res_c = format!("MnRes_{}_Str", sanitize_ident(obj));
                            let tmp = self.fresh_tmp();
                            self.emit_line(&format!(
                                "{} {} = mn_parse_{}({});",
                                res_c,
                                tmp,
                                sanitize_ident(obj),
                                a
                            ));
                            self.register_temp(tmp.clone(), res_ty);
                            return tmp;
                        }
                        if self.cg.checked.enums.contains_key(obj) {
                            let call_ty = self.expr_type(call_expr);
                            let ety = if matches!(call_ty, Type::Enum(_) | Type::GenericEnum(_, _))
                            {
                                call_ty
                            } else {
                                Type::Enum(obj.clone())
                            };
                            return self.emit_variant_construct(&ety, method, false, args);
                        }
                        if self.cg.checked.errors.contains_key(obj) {
                            let ety = Type::Error(obj.clone());
                            return self.emit_variant_construct(&ety, method, true, args);
                        }
                        if let Some(sig) = self
                            .cg
                            .checked
                            .methods
                            .get(&(obj.clone(), method.clone()))
                            .cloned()
                        {
                            let call_c = self.emit_method_call(
                                call_expr, base, obj, method, type_args, args, &sig,
                            );
                            let ret_ty = self.expr_type(call_expr);
                            let err_ty = sig.err.as_ref().map(|e| self.subst_type(e));
                            return self.wrap_call_result(call_c, &ret_ty, err_ty.as_ref());
                        }
                    }
                }

                // 3. Instance method calls
                let bty_raw = self.raw_expr_type(base);
                let bty = self.cg.canonical_type(&bty_raw);
                match &bty {
                    Type::Str => match method.as_str() {
                        "len" if args.is_empty() => {
                            let s = self.emit_expr(base);
                            return format!("mn_str_len({})", s);
                        }
                        "contains" if args.len() == 1 => {
                            let s = self.emit_expr(base);
                            let sub = self.emit_expr(&args[0]);
                            return format!("mn_str_contains({}, {})", s, sub);
                        }
                        "trim" if args.is_empty() => {
                            let s = self.emit_expr(base);
                            let tmp = self.fresh_tmp();
                            self.emit_line(&format!("MnStr {} = mn_str_trim({});", tmp, s));
                            self.register_temp(tmp.clone(), Type::Str);
                            return tmp;
                        }
                        "concat" if args.len() == 1 => {
                            let s = self.emit_expr(base);
                            let other = self.emit_expr(&args[0]);
                            let tmp = self.fresh_tmp();
                            self.emit_line(&format!(
                                "MnStr {} = mn_str_concat({}, {});",
                                tmp, s, other
                            ));
                            self.register_temp(tmp.clone(), Type::Str);
                            return tmp;
                        }
                        "lines" if args.is_empty() => {
                            let s = self.emit_expr(base);
                            let tmp = self.fresh_tmp();
                            self.emit_line(&format!("MnList_MnStr {} = mn_str_lines({});", tmp, s));
                            self.register_temp(tmp.clone(), Type::List(Box::new(Type::Str)));
                            return tmp;
                        }
                        "split" if args.len() == 1 => {
                            let s = self.emit_expr(base);
                            let sep = self.emit_expr(&args[0]);
                            let tmp = self.fresh_tmp();
                            self.emit_line(&format!(
                                "MnList_MnStr {} = mn_str_split({}, {});",
                                tmp, s, sep
                            ));
                            self.register_temp(tmp.clone(), Type::List(Box::new(Type::Str)));
                            return tmp;
                        }
                        "starts_with" if args.len() == 1 => {
                            let s = self.emit_expr(base);
                            let p = self.emit_expr(&args[0]);
                            return format!("mn_str_starts_with({}, {})", s, p);
                        }
                        "replace" if args.len() == 2 => {
                            let s = self.emit_expr(base);
                            let f = self.emit_expr(&args[0]);
                            let t = self.emit_expr(&args[1]);
                            let tmp = self.fresh_tmp();
                            self.emit_line(&format!(
                                "MnStr {} = mn_str_replace({}, {}, {});",
                                tmp, s, f, t
                            ));
                            self.register_temp(tmp.clone(), Type::Str);
                            return tmp;
                        }
                        _ => {}
                    },
                    Type::Int if method == "to_str" && args.is_empty() => {
                        let v = self.emit_expr(base);
                        let tmp = self.fresh_tmp();
                        self.emit_line(&format!("MnStr {} = mn_int_to_str({});", tmp, v));
                        self.register_temp(tmp.clone(), Type::Str);
                        return tmp;
                    }
                    Type::Int32 => match method.as_str() {
                        "to_int" if args.is_empty() => {
                            let v = self.emit_expr(base);
                            return format!("((int64_t)({}))", v);
                        }
                        "to_str" if args.is_empty() => {
                            let v = self.emit_expr(base);
                            let tmp = self.fresh_tmp();
                            self.emit_line(&format!("MnStr {} = mn_int32_to_str({});", tmp, v));
                            self.register_temp(tmp.clone(), Type::Str);
                            return tmp;
                        }
                        _ => {}
                    },
                    Type::Byte => match method.as_str() {
                        "to_int" if args.is_empty() => {
                            let v = self.emit_expr(base);
                            return format!("((int64_t)({}))", v);
                        }
                        "to_str" if args.is_empty() => {
                            let v = self.emit_expr(base);
                            let tmp = self.fresh_tmp();
                            self.emit_line(&format!("MnStr {} = mn_byte_to_str({});", tmp, v));
                            self.register_temp(tmp.clone(), Type::Str);
                            return tmp;
                        }
                        _ => {}
                    },
                    Type::Float if method == "to_str" && args.is_empty() => {
                        let v = self.emit_expr(base);
                        let tmp = self.fresh_tmp();
                        self.emit_line(&format!("MnStr {} = mn_float_to_str({});", tmp, v));
                        self.register_temp(tmp.clone(), Type::Str);
                        return tmp;
                    }
                    Type::Bool if method == "to_str" && args.is_empty() => {
                        let v = self.emit_expr(base);
                        return format!("mn_bool_to_str({})", v);
                    }
                    Type::List(inner) => {
                        let inner_id = self.cg.c_type_id(inner);
                        match method.as_str() {
                            "push" if args.len() == 1 => {
                                let val = self.emit_expr(&args[0]);
                                if self.is_lvalue(base) {
                                    let lval = self.emit_lvalue(base);
                                    self.emit_line(&format!(
                                        "mn_list_{}_push(&({}), {});",
                                        inner_id, lval, val
                                    ));
                                } else {
                                    let bval = self.emit_expr(base);
                                    let owned_b = self.take_or_retain(&bval, &bty);
                                    let tmp = self.fresh_tmp();
                                    let lct = self.cg.c_type(&bty);
                                    self.emit_line(&format!("{} {} = {};", lct, tmp, owned_b));
                                    self.register_temp(tmp.clone(), bty.clone());
                                    self.emit_line(&format!(
                                        "mn_list_{}_push(&{}, {});",
                                        inner_id, tmp, val
                                    ));
                                }
                                return "((uint8_t)0)".to_string();
                            }
                            "get" if args.len() == 1 => {
                                let l = self.emit_expr(base);
                                let i = self.emit_expr(&args[0]);
                                let opt_ty = Type::Option(inner.clone());
                                let opt_c = self.cg.c_type(&opt_ty);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "{} {} = mn_list_{}_get({}, {});",
                                    opt_c, tmp, inner_id, l, i
                                ));
                                self.register_temp(tmp.clone(), opt_ty);
                                return tmp;
                            }
                            "len" if args.is_empty() => {
                                let l = self.emit_expr(base);
                                return format!("mn_list_{}_len({})", inner_id, l);
                            }
                            _ => {}
                        }
                    }
                    Type::Map(k, v) => {
                        let kid = self.cg.c_type_id(k);
                        let vid = self.cg.c_type_id(v);
                        match method.as_str() {
                            "set" if args.len() == 2 => {
                                let kv = self.emit_expr(&args[0]);
                                let vv = self.emit_expr(&args[1]);
                                if self.is_lvalue(base) {
                                    let lval = self.emit_lvalue(base);
                                    self.emit_line(&format!(
                                        "mn_map_{}_{}_set(&({}), {}, {});",
                                        kid, vid, lval, kv, vv
                                    ));
                                } else {
                                    let bval = self.emit_expr(base);
                                    let owned_b = self.take_or_retain(&bval, &bty);
                                    let tmp = self.fresh_tmp();
                                    let mct = self.cg.c_type(&bty);
                                    self.emit_line(&format!("{} {} = {};", mct, tmp, owned_b));
                                    self.register_temp(tmp.clone(), bty.clone());
                                    self.emit_line(&format!(
                                        "mn_map_{}_{}_set(&{}, {}, {});",
                                        kid, vid, tmp, kv, vv
                                    ));
                                }
                                return "((uint8_t)0)".to_string();
                            }
                            "get" if args.len() == 1 => {
                                let m = self.emit_expr(base);
                                let kv = self.emit_expr(&args[0]);
                                let opt_ty = Type::Option(v.clone());
                                let opt_c = self.cg.c_type(&opt_ty);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "{} {} = mn_map_{}_{}_get({}, {});",
                                    opt_c, tmp, kid, vid, m, kv
                                ));
                                self.register_temp(tmp.clone(), opt_ty);
                                return tmp;
                            }
                            "has" if args.len() == 1 => {
                                let m = self.emit_expr(base);
                                let kv = self.emit_expr(&args[0]);
                                return format!("mn_map_{}_{}_has({}, {})", kid, vid, m, kv);
                            }
                            "remove" if args.len() == 1 => {
                                let kv = self.emit_expr(&args[0]);
                                let res = self.fresh_tmp();
                                if self.is_lvalue(base) {
                                    let lval = self.emit_lvalue(base);
                                    self.emit_line(&format!(
                                        "bool {} = mn_map_{}_{}_remove(&({}), {});",
                                        res, kid, vid, lval, kv
                                    ));
                                } else {
                                    let bval = self.emit_expr(base);
                                    let owned_b = self.take_or_retain(&bval, &bty);
                                    let tmp = self.fresh_tmp();
                                    let mct = self.cg.c_type(&bty);
                                    self.emit_line(&format!("{} {} = {};", mct, tmp, owned_b));
                                    self.register_temp(tmp.clone(), bty.clone());
                                    self.emit_line(&format!(
                                        "bool {} = mn_map_{}_{}_remove(&{}, {});",
                                        res, kid, vid, tmp, kv
                                    ));
                                }
                                return res;
                            }
                            "len" if args.is_empty() => {
                                let m = self.emit_expr(base);
                                return format!("mn_map_{}_{}_len({})", kid, vid, m);
                            }
                            "keys" if args.is_empty() => {
                                let m = self.emit_expr(base);
                                let l_ty = Type::List(k.clone());
                                let l_c = self.cg.c_type(&l_ty);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!(
                                    "{} {} = mn_map_{}_{}_keys({});",
                                    l_c, tmp, kid, vid, m
                                ));
                                self.register_temp(tmp.clone(), l_ty);
                                return tmp;
                            }
                            _ => {}
                        }
                    }
                    Type::Set(inner) => {
                        let tid = self.cg.c_type_id(inner);
                        match method.as_str() {
                            "insert" if args.len() == 1 => {
                                let vv = self.emit_expr(&args[0]);
                                let res = self.fresh_tmp();
                                if self.is_lvalue(base) {
                                    let lval = self.emit_lvalue(base);
                                    self.emit_line(&format!(
                                        "bool {} = mn_set_{}_insert(&({}), {});",
                                        res, tid, lval, vv
                                    ));
                                } else {
                                    let bval = self.emit_expr(base);
                                    let owned_b = self.take_or_retain(&bval, &bty);
                                    let tmp = self.fresh_tmp();
                                    let sct = self.cg.c_type(&bty);
                                    self.emit_line(&format!("{} {} = {};", sct, tmp, owned_b));
                                    self.register_temp(tmp.clone(), bty.clone());
                                    self.emit_line(&format!(
                                        "bool {} = mn_set_{}_insert(&{}, {});",
                                        res, tid, tmp, vv
                                    ));
                                }
                                return res;
                            }
                            "has" if args.len() == 1 => {
                                let s = self.emit_expr(base);
                                let vv = self.emit_expr(&args[0]);
                                return format!("mn_set_{}_has({}, {})", tid, s, vv);
                            }
                            "remove" if args.len() == 1 => {
                                let vv = self.emit_expr(&args[0]);
                                let res = self.fresh_tmp();
                                if self.is_lvalue(base) {
                                    let lval = self.emit_lvalue(base);
                                    self.emit_line(&format!(
                                        "bool {} = mn_set_{}_remove(&({}), {});",
                                        res, tid, lval, vv
                                    ));
                                } else {
                                    let bval = self.emit_expr(base);
                                    let owned_b = self.take_or_retain(&bval, &bty);
                                    let tmp = self.fresh_tmp();
                                    let sct = self.cg.c_type(&bty);
                                    self.emit_line(&format!("{} {} = {};", sct, tmp, owned_b));
                                    self.register_temp(tmp.clone(), bty.clone());
                                    self.emit_line(&format!(
                                        "bool {} = mn_set_{}_remove(&{}, {});",
                                        res, tid, tmp, vv
                                    ));
                                }
                                return res;
                            }
                            "len" if args.is_empty() => {
                                let s = self.emit_expr(base);
                                return format!("mn_set_{}_len({})", tid, s);
                            }
                            _ => {}
                        }
                    }
                    Type::Task(inner) if method == "join" && args.is_empty() => {
                        let t = self.emit_expr(base);
                        let tid = self.cg.c_type_id(inner);
                        let tc = self.cg.c_type(inner);
                        let tmp = self.fresh_tmp();
                        self.emit_line(&format!("{} {} = mn_task_{}_join({});", tc, tmp, tid, t));
                        self.register_temp(tmp.clone(), (**inner).clone());
                        return tmp;
                    }
                    Type::Option(inner) => match method.as_str() {
                        "is_some" if args.is_empty() => {
                            let o = self.emit_expr(base);
                            return format!("({}).is_some", o);
                        }
                        "is_none" if args.is_empty() => {
                            let o = self.emit_expr(base);
                            return format!("(!({}).is_some)", o);
                        }
                        "unwrap_or" if args.len() == 1 => {
                            let o = self.emit_expr(base);
                            let otmp = self.fresh_tmp();
                            self.emit_line(&format!("{} {} = {};", self.cg.c_type(&bty), otmp, o));
                            let res = self.fresh_tmp();
                            let ict = self.cg.c_type(inner);
                            self.emit_line(&format!(
                                "{} {} = {};",
                                ict,
                                res,
                                self.cg.zero_init(inner)
                            ));
                            self.emit_line(&format!("if ({}.is_some) {{", otmp));
                            self.indent += 1;
                            let retained_ok = self.cg.retain_expr(inner, &format!("{}.val", otmp));
                            self.emit_line(&format!("{} = {};", res, retained_ok));
                            self.indent -= 1;
                            self.emit_line("} else {");
                            self.indent += 1;
                            self.push_temp_frame();
                            let fb = self.emit_expr(&args[0]);
                            let owned_fb = self.take_or_retain(&fb, inner);
                            self.emit_line(&format!("{} = {};", res, owned_fb));
                            self.pop_and_flush_temp_frame(None);
                            self.indent -= 1;
                            self.emit_line("}");
                            self.register_temp(res.clone(), (**inner).clone());
                            return res;
                        }
                        _ => {}
                    },
                    Type::Result(_, _) => match method.as_str() {
                        "is_ok" if args.is_empty() => {
                            let r = self.emit_expr(base);
                            return format!("(!({}).is_err)", r);
                        }
                        "is_err" if args.is_empty() => {
                            let r = self.emit_expr(base);
                            return format!("(({}).is_err)", r);
                        }
                        _ => {}
                    },
                    _ => {}
                }

                // Fallback: check checked.methods by receiver type name (including Distinct)
                let owner_name = match &bty_raw {
                    Type::Distinct(n) | Type::Struct(n) | Type::GenericStruct(n, _) | Type::Enum(n) | Type::GenericEnum(n, _) => Some(n.clone()),
                    Type::Int => Some("Int".to_string()),
                    Type::Int32 => Some("Int32".to_string()),
                    Type::Byte => Some("Byte".to_string()),
                    Type::Float => Some("Float".to_string()),
                    Type::Bool => Some("Bool".to_string()),
                    Type::Str => Some("Str".to_string()),
                    _ => None,
                };
                if let Some(tname) = owner_name {
                    if let Some(sig) = self
                        .cg
                        .checked
                        .methods
                        .get(&(tname.clone(), method.clone()))
                        .cloned()
                    {
                        let call_c = self.emit_method_call(
                            call_expr, base, &tname, method, type_args, args, &sig,
                        );
                        let ret_ty = self.expr_type(call_expr);
                        let err_ty = sig.err.as_ref().map(|e| self.subst_type(e));
                        return self.wrap_call_result(call_c, &ret_ty, err_ty.as_ref());
                    }
                }

                // Generic fallback
                let mut evaled = Vec::new();
                for a in args {
                    evaled.push(self.emit_expr(a));
                }
                format!("mn_fn_{}({})", sanitize_ident(method), evaled.join(", "))
            }
            _ => "0".to_string(),
        }
    }

    fn emit_variant_construct(
        &mut self,
        enum_ty: &Type,
        vname: &str,
        is_error: bool,
        args: &[Expr],
    ) -> String {
        let ct = self.cg.c_type(enum_ty);
        let tag_suf = if is_error {
            ct.strip_prefix("MnErr_").unwrap_or(&ct).to_string()
        } else {
            ct.strip_prefix("MnE_").unwrap_or(&ct).to_string()
        };
        let tag_prefix = if is_error { "MnErrTag" } else { "MnTag" };
        let s_vname = sanitize_ident(vname);

        let variants = self.cg.enum_variants(enum_ty, is_error);
        let fields = variants
            .into_iter()
            .find(|v| v.name == vname)
            .map(|v| v.fields)
            .unwrap_or_default();

        let mut evaled = Vec::new();
        for (idx, arg) in args.iter().enumerate() {
            let (fname, fty) = fields
                .get(idx)
                .cloned()
                .unwrap_or_else(|| (format!("f{}", idx), self.expr_type(arg)));
            let val = self.emit_expr(arg);
            let owned = self.take_or_retain(&val, &fty);
            evaled.push((fname, owned));
        }

        let tmp = self.fresh_tmp();
        self.emit_line(&format!("{} {} = {{0}};", ct, tmp));
        self.emit_line(&format!(
            "{}.tag = {}_{}_{};",
            tmp, tag_prefix, tag_suf, s_vname
        ));
        for (fname, val) in evaled {
            self.emit_line(&format!(
                "{}.payload.{}.mn_f_{} = {};",
                tmp,
                s_vname,
                sanitize_ident(&fname),
                val
            ));
        }
        self.register_temp(tmp.clone(), enum_ty.clone());
        tmp
    }
}

fn collect_free_idents(expr: &Expr, seen: &mut HashSet<String>, out: &mut Vec<String>) {
    match &expr.kind {
        ExprKind::Ident(n) => {
            if seen.insert(n.clone()) {
                out.push(n.clone());
            }
        }
        ExprKind::List(elems) => {
            for e in elems {
                collect_free_idents(e, seen, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, fe) in fields {
                collect_free_idents(fe, seen, out);
            }
        }
        ExprKind::Field { base, .. } => {
            collect_free_idents(base, seen, out);
        }
        ExprKind::Index { base, index } => {
            collect_free_idents(base, seen, out);
            collect_free_idents(index, seen, out);
        }
        ExprKind::Call { callee, args, .. } => {
            collect_free_idents(callee, seen, out);
            for a in args {
                collect_free_idents(a, seen, out);
            }
        }
        ExprKind::Unary { expr: inner, .. } | ExprKind::Try(inner) | ExprKind::Spawn { expr: inner } => {
            collect_free_idents(inner, seen, out);
        }
        ExprKind::Binary { left, right, .. } => {
            collect_free_idents(left, seen, out);
            collect_free_idents(right, seen, out);
        }
        ExprKind::NullCoalesce { expr: a, fallback: b } => {
            collect_free_idents(a, seen, out);
            collect_free_idents(b, seen, out);
        }
        ExprKind::Catch {
            expr: inner,
            handler,
            ..
        } => {
            collect_free_idents(inner, seen, out);
            collect_free_idents_block(handler, seen, out);
        }
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            collect_free_idents(cond, seen, out);
            collect_free_idents_block(then_block, seen, out);
            if let Some(eb) = else_block {
                collect_free_idents_block(eb, seen, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_free_idents(scrutinee, seen, out);
            for arm in arms {
                collect_free_idents(&arm.body, seen, out);
            }
        }
        ExprKind::With { overrides, body } => {
            for ov in overrides {
                for a in &ov.args {
                    collect_free_idents(a, seen, out);
                }
            }
            collect_free_idents_block(body, seen, out);
        }
        ExprKind::Scope { body } | ExprKind::Block(body) => {
            collect_free_idents_block(body, seen, out);
        }
        _ => {}
    }
}

fn collect_free_idents_block(block: &Block, seen: &mut HashSet<String>, out: &mut Vec<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. } | Stmt::Fail { value, .. } => {
                collect_free_idents(value, seen, out);
            }
            Stmt::Assign { target, value, .. } => {
                collect_free_idents(target, seen, out);
                collect_free_idents(value, seen, out);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    collect_free_idents(v, seen, out);
                }
            }
            Stmt::While { cond, body, .. } => {
                collect_free_idents(cond, seen, out);
                collect_free_idents_block(body, seen, out);
            }
            Stmt::Loop { body, .. } => {
                collect_free_idents_block(body, seen, out);
            }
            Stmt::For { iter, body, .. } => {
                match iter {
                    ForIter::Range { start, end, .. } => {
                        collect_free_idents(start, seen, out);
                        collect_free_idents(end, seen, out);
                    }
                    ForIter::Expr(e) => collect_free_idents(e, seen, out),
                }
                collect_free_idents_block(body, seen, out);
            }
            Stmt::Expr(e) => collect_free_idents(e, seen, out),
            Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}

fn sanitize_ident(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        out.push('_');
    }
    out
}

fn c_int_lit(n: i64) -> String {
    if n == i64::MIN {
        "(-922372036854775807LL - 1LL)".to_string()
    } else {
        format!("{}LL", n)
    }
}

fn c_float_lit(f: f64) -> String {
    if f.is_nan() {
        "(0.0 / 0.0)".to_string()
    } else if f.is_infinite() {
        if f.is_sign_positive() {
            "(1.0 / 0.0)".to_string()
        } else {
            "(-1.0 / 0.0)".to_string()
        }
    } else {
        let s = format!("{}", f);
        if s.contains('.') || s.contains('e') || s.contains('E') {
            s
        } else {
            format!("{}.0", s)
        }
    }
}

fn c_raw_str_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push(b as char),
            other => {
                let _ = write!(out, "\\{:03o}", other);
            }
        }
    }
    out.push('"');
    out
}

fn c_str_lit(s: &str) -> String {
    format!("mn_str_lit({}, {}LL)", c_raw_str_lit(s), s.len())
}

fn binop_c(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::Eq => "==",
        BinOp::Neq => "!=",
        BinOp::Lt => "<",
        BinOp::Lte => "<=",
        BinOp::Gt => ">",
        BinOp::Gte => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::*;
    use crate::span::Span;
    use crate::types::*;
    use std::process::Command;

    fn sp(start: usize, end: usize) -> Span {
        Span::new(start, end, 1, start + 1, 1, end + 1)
    }

    fn empty_checked(program: Program) -> CheckedProgram {
        CheckedProgram {
            program,
            type_aliases: HashMap::new(),
            structs: HashMap::new(),
            enums: HashMap::new(),
            errors: HashMap::new(),
            traits: HashMap::new(),
            trait_impls: HashSet::new(),
            methods: HashMap::new(),
            functions: HashMap::new(),
            node_types: HashMap::new(),
            node_errors: HashMap::new(),
            generic_calls: HashMap::new(),
            method_targets: HashMap::new(),
            json_types: BTreeSet::new(),
        }
    }

    fn compile_and_run_c_with_opts(
        c_src: &str,
        tag: &str,
        opt: &str,
        pthread: bool,
    ) -> (i32, String, String) {
        let dir = std::env::temp_dir();
        let pid = std::process::id();
        let c_path = dir.join(format!("monster_cg_{}_{}.c", tag, pid));
        let bin_path = dir.join(format!("monster_cg_{}_{}", tag, pid));
        std::fs::write(&c_path, c_src).expect("write temp c file");

        let mut cmd = Command::new("gcc");
        cmd.args([
            "-std=c11",
            opt,
            "-Wall",
            "-Wextra",
            "-Wshadow",
            "-Werror",
        ]);
        if pthread {
            cmd.arg("-pthread");
        }
        cmd.arg(&c_path).arg("-o").arg(&bin_path);
        let compile = cmd.output().expect("invoke gcc");

        if !compile.status.success() {
            let _ = std::fs::remove_file(&c_path);
            panic!(
                "gcc failed:\nstdout:\n{}\nstderr:\n{}\n--- C SOURCE ---\n{}",
                String::from_utf8_lossy(&compile.stdout),
                String::from_utf8_lossy(&compile.stderr),
                c_src
            );
        }

        let run = Command::new(&bin_path).output().expect("run compiled binary");
        let _ = std::fs::remove_file(&c_path);
        let _ = std::fs::remove_file(&bin_path);
        (
            run.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&run.stdout).to_string(),
            String::from_utf8_lossy(&run.stderr).to_string(),
        )
    }

    fn compile_and_run_c(c_src: &str, tag: &str) -> (i32, String, String) {
        compile_and_run_c_with_opts(c_src, tag, "-O2", false)
    }

    fn compile_and_run_c_o3_pthread(c_src: &str, tag: &str) -> (i32, String, String) {
        compile_and_run_c_with_opts(c_src, tag, "-O3", true)
    }

    #[test]
    fn test_prelude_and_str_helpers_compile_strict() {
        let checked = empty_checked(Program { items: vec![] });
        let c = generate_c(&checked, false);
        assert!(c.contains("#define _POSIX_C_SOURCE 200809L"));
        assert!(c.contains("MnStrRc"));
        assert!(c.contains("mn_retain_MnStr"));
        assert!(c.contains("mn_drop_MnStr"));
        assert!(c.contains("mn_str_lit"));
        assert!(c.contains("mn_str_eq"));
        assert!(c.contains("mn_str_concat"));
        assert!(c.contains("mn_str_len"));
        assert!(c.contains("mn_str_contains"));
        assert!(c.contains("mn_str_trim"));
        assert!(c.contains("mn_int_to_str"));
        assert!(c.contains("mn_float_to_str"));
        assert!(c.contains("mn_bool_to_str"));
        assert!(c.contains("mn_clock_now_ms"));
        assert!(c.contains("mn_rand_int"));
        assert!(c.contains("mn_env_get"));

        let (code, _, _) = compile_and_run_c(&c, "prelude");
        assert_eq!(code, 0);
    }

    #[test]
    fn test_hello_and_string_ops() {
        let main_fn = FnDecl {
            is_pub: false,
            name: "main".into(),
            type_params: vec![],
            params: vec![],
            ret_type: None,
            err_type: None,
            uses: vec!["Io".into()],
            requires: vec![],
            ensures: vec![],
            body: Block {
                stmts: vec![
                    Stmt::Let {
                        name: "raw".into(),
                        mutable: false,
                        ty: Some(TypeExpr::Named {
                            name: "Str".into(),
                            args: vec![],
                            span: sp(1, 2),
                        }),
                        value: Expr {
                            kind: ExprKind::Str("  hi monster  ".into()),
                            span: sp(3, 4),
                        },
                        span: sp(5, 6),
                    },
                    Stmt::Let {
                        name: "trimmed".into(),
                        mutable: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Field {
                                        base: Box::new(Expr {
                                            kind: ExprKind::Ident("raw".into()),
                                            span: sp(7, 8),
                                        }),
                                        name: "trim".into(),
                                    },
                                    span: sp(9, 10),
                                }),
                                type_args: vec![],
                                args: vec![],
                            },
                            span: sp(11, 12),
                        },
                        span: sp(13, 14),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Field {
                                    base: Box::new(Expr {
                                        kind: ExprKind::Ident("Io".into()),
                                        span: sp(15, 16),
                                    }),
                                    name: "println".into(),
                                },
                                span: sp(17, 18),
                            }),
                            type_args: vec![],
                            args: vec![Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Add,
                                    left: Box::new(Expr {
                                        kind: ExprKind::Ident("trimmed".into()),
                                        span: sp(19, 20),
                                    }),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Str("!".into()),
                                        span: sp(21, 22),
                                    }),
                                },
                                span: sp(23, 24),
                            }],
                        },
                        span: sp(25, 26),
                    }),
                ],
                span: sp(27, 28),
            },
            span: sp(29, 30),
        };
        let mut checked = empty_checked(Program {
            items: vec![Item::Fn(main_fn)],
        });
        checked.functions.insert(
            "main".into(),
            FnSig {
                name: "main".into(),
                type_params: vec![],
                self_mode: None,
                params: vec![],
                ret: Type::Unit,
                err: None,
                uses: ["Io".to_string()].into_iter().collect(),
            },
        );
        checked.node_types.insert((3, 4), Type::Str);
        checked.node_types.insert((5, 6), Type::Str);
        checked.node_types.insert((7, 8), Type::Str);
        checked.node_types.insert((11, 12), Type::Str);
        checked.node_types.insert((13, 14), Type::Str);
        checked.node_types.insert((19, 20), Type::Str);
        checked.node_types.insert((21, 22), Type::Str);
        checked.node_types.insert((23, 24), Type::Str);

        let c = generate_c(&checked, false);
        let (code, stdout, _) = compile_and_run_c(&c, "str_ops");
        assert_eq!(code, 0);
        assert_eq!(stdout, "hi monster!\n");
    }

    #[test]
    fn test_refinement_parse_and_distinct_zero_cost() {
        let prog = Program {
            items: vec![
                Item::TypeAlias(TypeAliasDecl {
                    is_pub: false,
                    name: "Port".into(),
                    distinct: true,
                    base: TypeExpr::Named {
                        name: "Int".into(),
                        args: vec![],
                        span: sp(1, 2),
                    },
                    refinement: Some(Refinement::Range {
                        min: 1,
                        max: 65535,
                        inclusive: true,
                        span: sp(3, 4),
                    }),
                    span: sp(5, 6),
                }),
                Item::TypeAlias(TypeAliasDecl {
                    is_pub: false,
                    name: "UserId".into(),
                    distinct: true,
                    base: TypeExpr::Named {
                        name: "Str".into(),
                        args: vec![],
                        span: sp(7, 8),
                    },
                    refinement: Some(Refinement::Predicate {
                        target: RefineTarget::Len,
                        op: BinOp::Gt,
                        value: 0,
                        span: sp(9, 10),
                    }),
                    span: sp(11, 12),
                }),
                Item::Test(TestDecl {
                    name: "port and userid parse".into(),
                    body: Block {
                        stmts: vec![
                            Stmt::Let {
                                name: "p".into(),
                                mutable: false,
                                ty: None,
                                value: Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("Port".into()),
                                            span: sp(13, 14),
                                        }),
                                        type_args: vec![],
                                        args: vec![Expr {
                                            kind: ExprKind::Int(8080),
                                            span: sp(15, 16),
                                        }],
                                    },
                                    span: sp(17, 18),
                                },
                                span: sp(19, 20),
                            },
                            Stmt::Expr(Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("assert_eq".into()),
                                        span: sp(21, 22),
                                    }),
                                    type_args: vec![],
                                    args: vec![
                                        Expr {
                                            kind: ExprKind::Field {
                                                base: Box::new(Expr {
                                                    kind: ExprKind::Ident("p".into()),
                                                    span: sp(23, 24),
                                                }),
                                                name: "value".into(),
                                            },
                                            span: sp(25, 26),
                                        },
                                        Expr {
                                            kind: ExprKind::Int(8080),
                                            span: sp(27, 28),
                                        },
                                    ],
                                },
                                span: sp(29, 30),
                            }),
                            Stmt::Expr(Expr {
                                kind: ExprKind::Match {
                                    scrutinee: Box::new(Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Field {
                                                    base: Box::new(Expr {
                                                        kind: ExprKind::Ident("Port".into()),
                                                        span: sp(31, 32),
                                                    }),
                                                    name: "parse".into(),
                                                },
                                                span: sp(33, 34),
                                            }),
                                            type_args: vec![],
                                            args: vec![Expr {
                                                kind: ExprKind::Int(70000),
                                                span: sp(35, 36),
                                            }],
                                        },
                                        span: sp(37, 38),
                                    }),
                                    arms: vec![
                                        MatchArm {
                                            pattern: Pattern::Variant {
                                                enum_name: Some("Result".into()),
                                                variant_name: "Ok".into(),
                                                bindings: vec![Pattern::Wildcard(sp(39, 40))],
                                                span: sp(41, 42),
                                            },
                                            body: Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr {
                                                        kind: ExprKind::Ident("assert".into()),
                                                        span: sp(43, 44),
                                                    }),
                                                    type_args: vec![],
                                                    args: vec![Expr {
                                                        kind: ExprKind::Bool(false),
                                                        span: sp(45, 46),
                                                    }],
                                                },
                                                span: sp(47, 48),
                                            },
                                            span: sp(49, 50),
                                        },
                                        MatchArm {
                                            pattern: Pattern::Variant {
                                                enum_name: Some("Result".into()),
                                                variant_name: "Err".into(),
                                                bindings: vec![Pattern::Wildcard(sp(51, 52))],
                                                span: sp(53, 54),
                                            },
                                            body: Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr {
                                                        kind: ExprKind::Ident("assert".into()),
                                                        span: sp(55, 56),
                                                    }),
                                                    type_args: vec![],
                                                    args: vec![Expr {
                                                        kind: ExprKind::Bool(true),
                                                        span: sp(57, 58),
                                                    }],
                                                },
                                                span: sp(59, 60),
                                            },
                                            span: sp(61, 62),
                                        },
                                    ],
                                },
                                span: sp(63, 64),
                            }),
                            Stmt::Expr(Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("assert".into()),
                                        span: sp(65, 66),
                                    }),
                                    type_args: vec![],
                                    args: vec![Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Field {
                                                    base: Box::new(Expr {
                                                        kind: ExprKind::Call {
                                                            callee: Box::new(Expr {
                                                                kind: ExprKind::Field {
                                                                    base: Box::new(Expr {
                                                                        kind: ExprKind::Ident(
                                                                            "UserId".into(),
                                                                        ),
                                                                        span: sp(67, 68),
                                                                    }),
                                                                    name: "parse".into(),
                                                                },
                                                                span: sp(69, 70),
                                                            }),
                                                            type_args: vec![],
                                                            args: vec![Expr {
                                                                kind: ExprKind::Str("u_1".into()),
                                                                span: sp(71, 72),
                                                            }],
                                                        },
                                                        span: sp(73, 74),
                                                    }),
                                                    name: "is_ok".into(),
                                                },
                                                span: sp(75, 76),
                                            }),
                                            type_args: vec![],
                                            args: vec![],
                                        },
                                        span: sp(77, 78),
                                    }],
                                },
                                span: sp(79, 80),
                            }),
                        ],
                        span: sp(81, 82),
                    },
                    span: sp(83, 84),
                }),
            ],
        };

        let mut checked = empty_checked(prog);
        checked.type_aliases.insert(
            "Port".into(),
            TypeAliasInfo {
                name: "Port".into(),
                distinct: true,
                base: Type::Int,
                refinement: Some(Refinement::Range {
                    min: 1,
                    max: 65535,
                    inclusive: true,
                    span: sp(3, 4),
                }),
            },
        );
        checked.type_aliases.insert(
            "UserId".into(),
            TypeAliasInfo {
                name: "UserId".into(),
                distinct: true,
                base: Type::Str,
                refinement: Some(Refinement::Predicate {
                    target: RefineTarget::Len,
                    op: BinOp::Gt,
                    value: 0,
                    span: sp(9, 10),
                }),
            },
        );
        checked
            .node_types
            .insert((17, 18), Type::Distinct("Port".into()));
        checked
            .node_types
            .insert((19, 20), Type::Distinct("Port".into()));
        checked
            .node_types
            .insert((23, 24), Type::Distinct("Port".into()));
        checked.node_types.insert((25, 26), Type::Int);
        checked.node_types.insert(
            (37, 38),
            Type::Result(
                Box::new(Type::Distinct("Port".into())),
                Box::new(Type::Str),
            ),
        );
        checked.node_types.insert(
            (73, 74),
            Type::Result(
                Box::new(Type::Distinct("UserId".into())),
                Box::new(Type::Str),
            ),
        );

        let c = generate_c(&checked, true);
        assert!(c.contains("mn_parse_Port"));
        assert!(c.contains("mn_parse_UserId"));
        let (code, stdout, _) = compile_and_run_c(&c, "refine");
        assert_eq!(code, 0);
        assert!(stdout.contains("[PASS] port and userid parse"));
    }

    #[test]
    fn test_list_value_semantics_no_aliasing() {
        let test_decl = TestDecl {
            name: "list value semantics".into(),
            body: Block {
                stmts: vec![
                    Stmt::Let {
                        name: "a".into(),
                        mutable: true,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::List(vec![
                                Expr {
                                    kind: ExprKind::Int(1),
                                    span: sp(1, 2),
                                },
                                Expr {
                                    kind: ExprKind::Int(2),
                                    span: sp(3, 4),
                                },
                            ]),
                            span: sp(5, 6),
                        },
                        span: sp(7, 8),
                    },
                    Stmt::Let {
                        name: "b".into(),
                        mutable: true,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Ident("a".into()),
                            span: sp(9, 10),
                        },
                        span: sp(11, 12),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Field {
                                    base: Box::new(Expr {
                                        kind: ExprKind::Ident("b".into()),
                                        span: sp(13, 14),
                                    }),
                                    name: "push".into(),
                                },
                                span: sp(15, 16),
                            }),
                            type_args: vec![],
                            args: vec![Expr {
                                kind: ExprKind::Int(3),
                                span: sp(17, 18),
                            }],
                        },
                        span: sp(19, 20),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(21, 22),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                base: Box::new(Expr {
                                                    kind: ExprKind::Ident("a".into()),
                                                    span: sp(23, 24),
                                                }),
                                                name: "len".into(),
                                            },
                                            span: sp(25, 26),
                                        }),
                                        type_args: vec![],
                                        args: vec![],
                                    },
                                    span: sp(27, 28),
                                },
                                Expr {
                                    kind: ExprKind::Int(2),
                                    span: sp(29, 30),
                                },
                            ],
                        },
                        span: sp(31, 32),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(33, 34),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                base: Box::new(Expr {
                                                    kind: ExprKind::Ident("b".into()),
                                                    span: sp(35, 36),
                                                }),
                                                name: "len".into(),
                                            },
                                            span: sp(37, 38),
                                        }),
                                        type_args: vec![],
                                        args: vec![],
                                    },
                                    span: sp(39, 40),
                                },
                                Expr {
                                    kind: ExprKind::Int(3),
                                    span: sp(41, 42),
                                },
                            ],
                        },
                        span: sp(43, 44),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(45, 46),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::NullCoalesce {
                                        expr: Box::new(Expr {
                                            kind: ExprKind::Index {
                                                base: Box::new(Expr {
                                                    kind: ExprKind::Ident("a".into()),
                                                    span: sp(47, 48),
                                                }),
                                                index: Box::new(Expr {
                                                    kind: ExprKind::Int(0),
                                                    span: sp(49, 50),
                                                }),
                                            },
                                            span: sp(51, 52),
                                        }),
                                        fallback: Box::new(Expr {
                                            kind: ExprKind::Int(0),
                                            span: sp(53, 54),
                                        }),
                                    },
                                    span: sp(55, 56),
                                },
                                Expr {
                                    kind: ExprKind::Int(1),
                                    span: sp(57, 58),
                                },
                            ],
                        },
                        span: sp(59, 60),
                    }),
                ],
                span: sp(61, 62),
            },
            span: sp(63, 64),
        };

        let mut checked = empty_checked(Program {
            items: vec![Item::Test(test_decl)],
        });
        let list_int = Type::List(Box::new(Type::Int));
        checked.node_types.insert((5, 6), list_int.clone());
        checked.node_types.insert((7, 8), list_int.clone());
        checked.node_types.insert((9, 10), list_int.clone());
        checked.node_types.insert((11, 12), list_int.clone());
        checked
            .node_types
            .insert((51, 52), Type::Option(Box::new(Type::Int)));
        checked.node_types.insert((55, 56), Type::Int);

        let c = generate_c(&checked, true);
        let (code, stdout, _) = compile_and_run_c(&c, "list_val");
        assert_eq!(code, 0);
        assert!(stdout.contains("[PASS] list value semantics"));
    }

    #[test]
    fn test_capabilities_with_overrides_and_restore() {
        let test_decl = TestDecl {
            name: "capabilities with restore".into(),
            body: Block {
                stmts: vec![Stmt::Expr(Expr {
                    kind: ExprKind::With {
                        overrides: vec![
                            CapOverride {
                                cap: "Clock".into(),
                                method: "fixed".into(),
                                args: vec![Expr {
                                    kind: ExprKind::Int(1700000000000),
                                    span: sp(1, 2),
                                }],
                                span: sp(3, 4),
                            },
                            CapOverride {
                                cap: "Env".into(),
                                method: "mock".into(),
                                args: vec![
                                    Expr {
                                        kind: ExprKind::Str("APP_MODE".into()),
                                        span: sp(5, 6),
                                    },
                                    Expr {
                                        kind: ExprKind::Str("prod".into()),
                                        span: sp(7, 8),
                                    },
                                ],
                                span: sp(9, 10),
                            },
                            CapOverride {
                                cap: "Rand".into(),
                                method: "seeded".into(),
                                args: vec![Expr {
                                    kind: ExprKind::Int(42),
                                    span: sp(11, 12),
                                }],
                                span: sp(13, 14),
                            },
                        ],
                        body: Block {
                            stmts: vec![
                                Stmt::Expr(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("assert_eq".into()),
                                            span: sp(15, 16),
                                        }),
                                        type_args: vec![],
                                        args: vec![
                                            Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr {
                                                        kind: ExprKind::Field {
                                                            base: Box::new(Expr {
                                                                kind: ExprKind::Ident(
                                                                    "Clock".into(),
                                                                ),
                                                                span: sp(17, 18),
                                                            }),
                                                            name: "now_ms".into(),
                                                        },
                                                        span: sp(19, 20),
                                                    }),
                                                    type_args: vec![],
                                                    args: vec![],
                                                },
                                                span: sp(21, 22),
                                            },
                                            Expr {
                                                kind: ExprKind::Int(1700000000000),
                                                span: sp(23, 24),
                                            },
                                        ],
                                    },
                                    span: sp(25, 26),
                                }),
                                Stmt::Expr(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("assert_eq".into()),
                                            span: sp(27, 28),
                                        }),
                                        type_args: vec![],
                                        args: vec![
                                            Expr {
                                                kind: ExprKind::NullCoalesce {
                                                    expr: Box::new(Expr {
                                                        kind: ExprKind::Call {
                                                            callee: Box::new(Expr {
                                                                kind: ExprKind::Field {
                                                                    base: Box::new(Expr {
                                                                        kind: ExprKind::Ident(
                                                                            "Env".into(),
                                                                        ),
                                                                        span: sp(29, 30),
                                                                    }),
                                                                    name: "get".into(),
                                                                },
                                                                span: sp(31, 32),
                                                            }),
                                                            type_args: vec![],
                                                            args: vec![Expr {
                                                                kind: ExprKind::Str(
                                                                    "APP_MODE".into(),
                                                                ),
                                                                span: sp(33, 34),
                                                            }],
                                                        },
                                                        span: sp(35, 36),
                                                    }),
                                                    fallback: Box::new(Expr {
                                                        kind: ExprKind::Str("dev".into()),
                                                        span: sp(37, 38),
                                                    }),
                                                },
                                                span: sp(39, 40),
                                            },
                                            Expr {
                                                kind: ExprKind::Str("prod".into()),
                                                span: sp(41, 42),
                                            },
                                        ],
                                    },
                                    span: sp(43, 44),
                                }),
                                Stmt::Let {
                                    name: "r".into(),
                                    mutable: false,
                                    ty: None,
                                    value: Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Field {
                                                    base: Box::new(Expr {
                                                        kind: ExprKind::Ident("Rand".into()),
                                                        span: sp(45, 46),
                                                    }),
                                                    name: "int".into(),
                                                },
                                                span: sp(47, 48),
                                            }),
                                            type_args: vec![],
                                            args: vec![
                                                Expr {
                                                    kind: ExprKind::Int(1),
                                                    span: sp(49, 50),
                                                },
                                                Expr {
                                                    kind: ExprKind::Int(10),
                                                    span: sp(51, 52),
                                                },
                                            ],
                                        },
                                        span: sp(53, 54),
                                    },
                                    span: sp(55, 56),
                                },
                                Stmt::Expr(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("assert".into()),
                                            span: sp(57, 58),
                                        }),
                                        type_args: vec![],
                                        args: vec![Expr {
                                            kind: ExprKind::Binary {
                                                op: BinOp::And,
                                                left: Box::new(Expr {
                                                    kind: ExprKind::Binary {
                                                        op: BinOp::Gte,
                                                        left: Box::new(Expr {
                                                            kind: ExprKind::Ident("r".into()),
                                                            span: sp(59, 60),
                                                        }),
                                                        right: Box::new(Expr {
                                                            kind: ExprKind::Int(1),
                                                            span: sp(61, 62),
                                                        }),
                                                    },
                                                    span: sp(63, 64),
                                                }),
                                                right: Box::new(Expr {
                                                    kind: ExprKind::Binary {
                                                        op: BinOp::Lte,
                                                        left: Box::new(Expr {
                                                            kind: ExprKind::Ident("r".into()),
                                                            span: sp(65, 66),
                                                        }),
                                                        right: Box::new(Expr {
                                                            kind: ExprKind::Int(10),
                                                            span: sp(67, 68),
                                                        }),
                                                    },
                                                    span: sp(69, 70),
                                                }),
                                            },
                                            span: sp(71, 72),
                                        }],
                                    },
                                    span: sp(73, 74),
                                }),
                            ],
                            span: sp(75, 76),
                        },
                    },
                    span: sp(77, 78),
                })],
                span: sp(79, 80),
            },
            span: sp(81, 82),
        };

        let mut checked = empty_checked(Program {
            items: vec![Item::Test(test_decl)],
        });
        checked
            .node_types
            .insert((35, 36), Type::Option(Box::new(Type::Str)));
        checked.node_types.insert((39, 40), Type::Str);

        let c = generate_c(&checked, true);
        let (code, stdout, _) = compile_and_run_c(&c, "caps");
        assert_eq!(code, 0);
        assert!(stdout.contains("[PASS] capabilities with restore"));
    }

    #[test]
    fn test_errors_try_catch_and_contracts() {
        let err_decl = ErrorDecl {
            is_pub: false,
            name: "AppErr".into(),
            variants: vec![
                Variant {
                    name: "Bad".into(),
                    fields: vec![Field {
                        name: "msg".into(),
                        ty: TypeExpr::Named {
                            name: "Str".into(),
                            args: vec![],
                            span: sp(1, 2),
                        },
                        span: sp(3, 4),
                    }],
                    span: sp(5, 6),
                },
                Variant {
                    name: "Zero".into(),
                    fields: vec![],
                    span: sp(7, 8),
                },
            ],
            span: sp(9, 10),
        };

        let helper_fn = FnDecl {
            is_pub: false,
            name: "safe_inc".into(),
            type_params: vec![],
            params: vec![Param {
                name: "x".into(),
                is_mut: false,
                ty: TypeExpr::Named {
                    name: "Int".into(),
                    args: vec![],
                    span: sp(11, 12),
                },
                span: sp(13, 14),
            }],
            ret_type: Some(TypeExpr::Named {
                name: "Int".into(),
                args: vec![],
                span: sp(15, 16),
            }),
            err_type: Some(TypeExpr::Named {
                name: "AppErr".into(),
                args: vec![],
                span: sp(17, 18),
            }),
            uses: vec![],
            requires: vec![Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Gte,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident("x".into()),
                        span: sp(19, 20),
                    }),
                    right: Box::new(Expr {
                        kind: ExprKind::Int(0),
                        span: sp(21, 22),
                    }),
                },
                span: sp(23, 24),
            }],
            ensures: vec![Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Gt,
                    left: Box::new(Expr {
                        kind: ExprKind::Ident("result".into()),
                        span: sp(25, 26),
                    }),
                    right: Box::new(Expr {
                        kind: ExprKind::Ident("x".into()),
                        span: sp(27, 28),
                    }),
                },
                span: sp(29, 30),
            }],
            body: Block {
                stmts: vec![Stmt::Expr(Expr {
                    kind: ExprKind::If {
                        cond: Box::new(Expr {
                            kind: ExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(Expr {
                                    kind: ExprKind::Ident("x".into()),
                                    span: sp(31, 32),
                                }),
                                right: Box::new(Expr {
                                    kind: ExprKind::Int(0),
                                    span: sp(33, 34),
                                }),
                            },
                            span: sp(35, 36),
                        }),
                        then_block: Block {
                            stmts: vec![Stmt::Fail {
                                value: Expr {
                                    kind: ExprKind::Field {
                                        base: Box::new(Expr {
                                            kind: ExprKind::Ident("AppErr".into()),
                                            span: sp(37, 38),
                                        }),
                                        name: "Zero".into(),
                                    },
                                    span: sp(39, 40),
                                },
                                span: sp(41, 42),
                            }],
                            span: sp(43, 44),
                        },
                        else_block: Some(Block {
                            stmts: vec![Stmt::Return {
                                value: Some(Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Add,
                                        left: Box::new(Expr {
                                            kind: ExprKind::Ident("x".into()),
                                            span: sp(45, 46),
                                        }),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Int(1),
                                            span: sp(47, 48),
                                        }),
                                    },
                                    span: sp(49, 50),
                                }),
                                span: sp(51, 52),
                            }],
                            span: sp(53, 54),
                        }),
                    },
                    span: sp(55, 56),
                })],
                span: sp(57, 58),
            },
            span: sp(59, 60),
        };

        let caller_fn = FnDecl {
            is_pub: false,
            name: "propagate".into(),
            type_params: vec![],
            params: vec![Param {
                name: "x".into(),
                is_mut: false,
                ty: TypeExpr::Named {
                    name: "Int".into(),
                    args: vec![],
                    span: sp(61, 62),
                },
                span: sp(63, 64),
            }],
            ret_type: Some(TypeExpr::Named {
                name: "Int".into(),
                args: vec![],
                span: sp(65, 66),
            }),
            err_type: Some(TypeExpr::Named {
                name: "AppErr".into(),
                args: vec![],
                span: sp(67, 68),
            }),
            uses: vec![],
            requires: vec![],
            ensures: vec![],
            body: Block {
                stmts: vec![
                    Stmt::Let {
                        name: "v".into(),
                        mutable: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Try(Box::new(Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Ident("safe_inc".into()),
                                        span: sp(69, 70),
                                    }),
                                    type_args: vec![],
                                    args: vec![Expr {
                                        kind: ExprKind::Ident("x".into()),
                                        span: sp(71, 72),
                                    }],
                                },
                                span: sp(73, 74),
                            })),
                            span: sp(75, 76),
                        },
                        span: sp(77, 78),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Mul,
                            left: Box::new(Expr {
                                kind: ExprKind::Ident("v".into()),
                                span: sp(79, 80),
                            }),
                            right: Box::new(Expr {
                                kind: ExprKind::Int(2),
                                span: sp(81, 82),
                            }),
                        },
                        span: sp(83, 84),
                    }),
                ],
                span: sp(85, 86),
            },
            span: sp(87, 88),
        };

        let test_decl = TestDecl {
            name: "try catch works".into(),
            body: Block {
                stmts: vec![
                    Stmt::Let {
                        name: "a".into(),
                        mutable: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Catch {
                                expr: Box::new(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("propagate".into()),
                                            span: sp(89, 90),
                                        }),
                                        type_args: vec![],
                                        args: vec![Expr {
                                            kind: ExprKind::Int(0),
                                            span: sp(91, 92),
                                        }],
                                    },
                                    span: sp(93, 94),
                                }),
                                err_var: "e".into(),
                                handler: Block {
                                    stmts: vec![Stmt::Expr(Expr {
                                        kind: ExprKind::Match {
                                            scrutinee: Box::new(Expr {
                                                kind: ExprKind::Ident("e".into()),
                                                span: sp(95, 96),
                                            }),
                                            arms: vec![
                                                MatchArm {
                                                    pattern: Pattern::Variant {
                                                        enum_name: Some("AppErr".into()),
                                                        variant_name: "Zero".into(),
                                                        bindings: vec![],
                                                        span: sp(97, 98),
                                                    },
                                                    body: Expr {
                                                        kind: ExprKind::Int(-1),
                                                        span: sp(99, 100),
                                                    },
                                                    span: sp(101, 102),
                                                },
                                                MatchArm {
                                                    pattern: Pattern::Wildcard(sp(103, 104)),
                                                    body: Expr {
                                                        kind: ExprKind::Int(-2),
                                                        span: sp(105, 106),
                                                    },
                                                    span: sp(107, 108),
                                                },
                                            ],
                                        },
                                        span: sp(109, 110),
                                    })],
                                    span: sp(111, 112),
                                },
                            },
                            span: sp(113, 114),
                        },
                        span: sp(115, 116),
                    },
                    Stmt::Let {
                        name: "b".into(),
                        mutable: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Catch {
                                expr: Box::new(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("propagate".into()),
                                            span: sp(117, 118),
                                        }),
                                        type_args: vec![],
                                        args: vec![Expr {
                                            kind: ExprKind::Int(4),
                                            span: sp(119, 120),
                                        }],
                                    },
                                    span: sp(121, 122),
                                }),
                                err_var: "_".into(),
                                handler: Block {
                                    stmts: vec![Stmt::Expr(Expr {
                                        kind: ExprKind::Int(0),
                                        span: sp(123, 124),
                                    })],
                                    span: sp(125, 126),
                                },
                            },
                            span: sp(127, 128),
                        },
                        span: sp(129, 130),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(131, 132),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Ident("a".into()),
                                    span: sp(133, 134),
                                },
                                Expr {
                                    kind: ExprKind::Int(-1),
                                    span: sp(135, 136),
                                },
                            ],
                        },
                        span: sp(137, 138),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(139, 140),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Ident("b".into()),
                                    span: sp(141, 142),
                                },
                                Expr {
                                    kind: ExprKind::Int(10),
                                    span: sp(143, 144),
                                },
                            ],
                        },
                        span: sp(145, 146),
                    }),
                ],
                span: sp(147, 148),
            },
            span: sp(149, 150),
        };

        let mut checked = empty_checked(Program {
            items: vec![
                Item::ErrorDecl(err_decl),
                Item::Fn(helper_fn),
                Item::Fn(caller_fn),
                Item::Test(test_decl),
            ],
        });
        checked.errors.insert(
            "AppErr".into(),
            EnumInfo {
                name: "AppErr".into(),
                type_params: vec![],
                variants: vec![
                    VariantInfo {
                        name: "Bad".into(),
                        fields: vec![("msg".into(), Type::Str)],
                    },
                    VariantInfo {
                        name: "Zero".into(),
                        fields: vec![],
                    },
                ],
            },
        );
        checked.functions.insert(
            "safe_inc".into(),
            FnSig {
                name: "safe_inc".into(),
                type_params: vec![],
                self_mode: None,
                params: vec![("x".into(), Type::Int)],
                ret: Type::Int,
                err: Some(Type::Error("AppErr".into())),
                uses: BTreeSet::new(),
            },
        );
        checked.functions.insert(
            "propagate".into(),
            FnSig {
                name: "propagate".into(),
                type_params: vec![],
                self_mode: None,
                params: vec![("x".into(), Type::Int)],
                ret: Type::Int,
                err: Some(Type::Error("AppErr".into())),
                uses: BTreeSet::new(),
            },
        );
        checked.node_types.insert((75, 76), Type::Int);
        checked.node_types.insert((77, 78), Type::Int);
        checked.node_types.insert((109, 110), Type::Int);
        checked.node_types.insert((113, 114), Type::Int);
        checked.node_types.insert((115, 116), Type::Int);
        checked.node_types.insert((127, 128), Type::Int);
        checked.node_types.insert((129, 130), Type::Int);

        let c = generate_c(&checked, true);
        let (code, stdout, _) = compile_and_run_c(&c, "try_catch");
        assert_eq!(code, 0);
        assert!(stdout.contains("[PASS] try catch works"));
    }

    #[test]
    fn test_recursive_struct_and_loops_and_test_failure_reporting() {
        let node_struct = StructDecl {
            is_pub: false,
            name: "Node".into(),
            type_params: vec![],
            fields: vec![
                Field {
                    name: "val".into(),
                    ty: TypeExpr::Named {
                        name: "Int".into(),
                        args: vec![],
                        span: sp(1, 2),
                    },
                    span: sp(3, 4),
                },
                Field {
                    name: "children".into(),
                    ty: TypeExpr::Named {
                        name: "List".into(),
                        args: vec![TypeExpr::Named {
                            name: "Node".into(),
                            args: vec![],
                            span: sp(5, 6),
                        }],
                        span: sp(7, 8),
                    },
                    span: sp(9, 10),
                },
            ],
            span: sp(11, 12),
        };

        let pass_test = TestDecl {
            name: "loops and structs".into(),
            body: Block {
                stmts: vec![
                    Stmt::Let {
                        name: "sum".into(),
                        mutable: true,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Int(0),
                            span: sp(13, 14),
                        },
                        span: sp(15, 16),
                    },
                    Stmt::For {
                        var: "i".into(),
                        iter: ForIter::Range {
                            start: Expr {
                                kind: ExprKind::Int(1),
                                span: sp(17, 18),
                            },
                            end: Expr {
                                kind: ExprKind::Int(5),
                                span: sp(19, 20),
                            },
                            inclusive: true,
                        },
                        body: Block {
                            stmts: vec![Stmt::Assign {
                                target: Expr {
                                    kind: ExprKind::Ident("sum".into()),
                                    span: sp(21, 22),
                                },
                                value: Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Add,
                                        left: Box::new(Expr {
                                            kind: ExprKind::Ident("sum".into()),
                                            span: sp(23, 24),
                                        }),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Ident("i".into()),
                                            span: sp(25, 26),
                                        }),
                                    },
                                    span: sp(27, 28),
                                },
                                span: sp(29, 30),
                            }],
                            span: sp(31, 32),
                        },
                        span: sp(33, 34),
                    },
                    Stmt::Let {
                        name: "n".into(),
                        mutable: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::StructLit {
                                name: "Node".into(),
                                type_args: vec![],
                                fields: vec![
                                    (
                                        "val".into(),
                                        Expr {
                                            kind: ExprKind::Ident("sum".into()),
                                            span: sp(35, 36),
                                        },
                                    ),
                                    (
                                        "children".into(),
                                        Expr {
                                            kind: ExprKind::List(vec![]),
                                            span: sp(37, 38),
                                        },
                                    ),
                                ],
                            },
                            span: sp(39, 40),
                        },
                        span: sp(41, 42),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(43, 44),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Field {
                                        base: Box::new(Expr {
                                            kind: ExprKind::Ident("n".into()),
                                            span: sp(45, 46),
                                        }),
                                        name: "val".into(),
                                    },
                                    span: sp(47, 48),
                                },
                                Expr {
                                    kind: ExprKind::Int(15),
                                    span: sp(49, 50),
                                },
                            ],
                        },
                        span: sp(51, 52),
                    }),
                ],
                span: sp(53, 54),
            },
            span: sp(55, 56),
        };

        let fail_test = TestDecl {
            name: "intentional fail".into(),
            body: Block {
                stmts: vec![Stmt::Expr(Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(Expr {
                            kind: ExprKind::Ident("assert".into()),
                            span: sp(57, 58),
                        }),
                        type_args: vec![],
                        args: vec![Expr {
                            kind: ExprKind::Bool(false),
                            span: sp(59, 60),
                        }],
                    },
                    span: sp(61, 62),
                })],
                span: sp(63, 64),
            },
            span: sp(65, 66),
        };

        let mut checked = empty_checked(Program {
            items: vec![
                Item::Struct(node_struct),
                Item::Test(pass_test),
                Item::Test(fail_test),
            ],
        });
        let list_node = Type::List(Box::new(Type::Struct("Node".into())));
        checked.structs.insert(
            "Node".into(),
            StructInfo {
                name: "Node".into(),
                type_params: vec![],
                fields: vec![
                    ("val".into(), Type::Int),
                    ("children".into(), list_node.clone()),
                ],
            },
        );
        checked.node_types.insert((37, 38), list_node);
        checked
            .node_types
            .insert((39, 40), Type::Struct("Node".into()));
        checked
            .node_types
            .insert((41, 42), Type::Struct("Node".into()));

        let c = generate_c(&checked, true);
        let (code, stdout, _) = compile_and_run_c(&c, "rec_fail");
        assert_eq!(code, 1);
        assert!(stdout.contains("[PASS] loops and structs"));
        assert!(stdout.contains("[FAIL] intentional fail"));
    }

    #[test]
    fn test_enum_match_while_for_list_and_nested_with_return() {
        let enum_decl = EnumDecl {
            is_pub: false,
            name: "Status".into(),
            type_params: vec![],
            variants: vec![
                Variant {
                    name: "Active".into(),
                    fields: vec![],
                    span: sp(1, 2),
                },
                Variant {
                    name: "Code".into(),
                    fields: vec![Field {
                        name: "val".into(),
                        ty: TypeExpr::Named {
                            name: "Int".into(),
                            args: vec![],
                            span: sp(3, 4),
                        },
                        span: sp(5, 6),
                    }],
                    span: sp(7, 8),
                },
            ],
            span: sp(9, 10),
        };

        let helper = FnDecl {
            is_pub: false,
            name: "helper".into(),
            type_params: vec![],
            params: vec![],
            ret_type: Some(TypeExpr::Named {
                name: "Int".into(),
                args: vec![],
                span: sp(11, 12),
            }),
            err_type: None,
            uses: vec!["Clock".into()],
            requires: vec![],
            ensures: vec![],
            body: Block {
                stmts: vec![Stmt::Expr(Expr {
                    kind: ExprKind::With {
                        overrides: vec![CapOverride {
                            cap: "Clock".into(),
                            method: "fixed".into(),
                            args: vec![Expr {
                                kind: ExprKind::Int(500),
                                span: sp(13, 14),
                            }],
                            span: sp(15, 16),
                        }],
                        body: Block {
                            stmts: vec![Stmt::Return {
                                value: Some(Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                base: Box::new(Expr {
                                                    kind: ExprKind::Ident("Clock".into()),
                                                    span: sp(17, 18),
                                                }),
                                                name: "now_ms".into(),
                                            },
                                            span: sp(19, 20),
                                        }),
                                        type_args: vec![],
                                        args: vec![],
                                    },
                                    span: sp(21, 22),
                                }),
                                span: sp(23, 24),
                            }],
                            span: sp(25, 26),
                        },
                    },
                    span: sp(27, 28),
                })],
                span: sp(29, 30),
            },
            span: sp(31, 32),
        };

        let test_decl = TestDecl {
            name: "enum while for_list with_restore".into(),
            body: Block {
                stmts: vec![
                    Stmt::Expr(Expr {
                        kind: ExprKind::With {
                            overrides: vec![CapOverride {
                                cap: "Clock".into(),
                                method: "fixed".into(),
                                args: vec![Expr {
                                    kind: ExprKind::Int(1234),
                                    span: sp(33, 34),
                                }],
                                span: sp(35, 36),
                            }],
                            body: Block {
                                stmts: vec![
                                    Stmt::Expr(Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident("assert_eq".into()),
                                                span: sp(37, 38),
                                            }),
                                            type_args: vec![],
                                            args: vec![
                                                Expr {
                                                    kind: ExprKind::Call {
                                                        callee: Box::new(Expr {
                                                            kind: ExprKind::Ident("helper".into()),
                                                            span: sp(39, 40),
                                                        }),
                                                        type_args: vec![],
                                                        args: vec![],
                                                    },
                                                    span: sp(41, 42),
                                                },
                                                Expr {
                                                    kind: ExprKind::Int(500),
                                                    span: sp(43, 44),
                                                },
                                            ],
                                        },
                                        span: sp(45, 46),
                                    }),
                                    Stmt::Expr(Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident("assert_eq".into()),
                                                span: sp(47, 48),
                                            }),
                                            type_args: vec![],
                                            args: vec![
                                                Expr {
                                                    kind: ExprKind::Call {
                                                        callee: Box::new(Expr {
                                                            kind: ExprKind::Field {
                                                                base: Box::new(Expr {
                                                                    kind: ExprKind::Ident(
                                                                        "Clock".into(),
                                                                    ),
                                                                    span: sp(49, 50),
                                                                }),
                                                                name: "now_ms".into(),
                                                            },
                                                            span: sp(51, 52),
                                                        }),
                                                        type_args: vec![],
                                                        args: vec![],
                                                    },
                                                    span: sp(53, 54),
                                                },
                                                Expr {
                                                    kind: ExprKind::Int(1234),
                                                    span: sp(55, 56),
                                                },
                                            ],
                                        },
                                        span: sp(57, 58),
                                    }),
                                ],
                                span: sp(59, 60),
                            },
                        },
                        span: sp(61, 62),
                    }),
                    Stmt::Let {
                        name: "st".into(),
                        mutable: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Field {
                                        base: Box::new(Expr {
                                            kind: ExprKind::Ident("Status".into()),
                                            span: sp(63, 64),
                                        }),
                                        name: "Code".into(),
                                    },
                                    span: sp(65, 66),
                                }),
                                type_args: vec![],
                                args: vec![Expr {
                                    kind: ExprKind::Int(42),
                                    span: sp(67, 68),
                                }],
                            },
                            span: sp(69, 70),
                        },
                        span: sp(71, 72),
                    },
                    Stmt::Let {
                        name: "got".into(),
                        mutable: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Match {
                                scrutinee: Box::new(Expr {
                                    kind: ExprKind::Ident("st".into()),
                                    span: sp(73, 74),
                                }),
                                arms: vec![
                                    MatchArm {
                                        pattern: Pattern::Variant {
                                            enum_name: Some("Status".into()),
                                            variant_name: "Active".into(),
                                            bindings: vec![],
                                            span: sp(75, 76),
                                        },
                                        body: Expr {
                                            kind: ExprKind::Int(0),
                                            span: sp(77, 78),
                                        },
                                        span: sp(79, 80),
                                    },
                                    MatchArm {
                                        pattern: Pattern::Variant {
                                            enum_name: Some("Status".into()),
                                            variant_name: "Code".into(),
                                            bindings: vec![Pattern::Ident("v".into(), sp(81, 82))],
                                            span: sp(83, 84),
                                        },
                                        body: Expr {
                                            kind: ExprKind::Ident("v".into()),
                                            span: sp(85, 86),
                                        },
                                        span: sp(87, 88),
                                    },
                                ],
                            },
                            span: sp(89, 90),
                        },
                        span: sp(91, 92),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(93, 94),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Ident("got".into()),
                                    span: sp(95, 96),
                                },
                                Expr {
                                    kind: ExprKind::Int(42),
                                    span: sp(97, 98),
                                },
                            ],
                        },
                        span: sp(99, 100),
                    }),
                    Stmt::Let {
                        name: "items".into(),
                        mutable: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::List(vec![
                                Expr {
                                    kind: ExprKind::Int(10),
                                    span: sp(101, 102),
                                },
                                Expr {
                                    kind: ExprKind::Int(20),
                                    span: sp(103, 104),
                                },
                            ]),
                            span: sp(105, 106),
                        },
                        span: sp(107, 108),
                    },
                    Stmt::Let {
                        name: "acc".into(),
                        mutable: true,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Int(0),
                            span: sp(109, 110),
                        },
                        span: sp(111, 112),
                    },
                    Stmt::For {
                        var: "x".into(),
                        iter: ForIter::Expr(Expr {
                            kind: ExprKind::Ident("items".into()),
                            span: sp(113, 114),
                        }),
                        body: Block {
                            stmts: vec![Stmt::Assign {
                                target: Expr {
                                    kind: ExprKind::Ident("acc".into()),
                                    span: sp(115, 116),
                                },
                                value: Expr {
                                    kind: ExprKind::Binary {
                                        op: BinOp::Add,
                                        left: Box::new(Expr {
                                            kind: ExprKind::Ident("acc".into()),
                                            span: sp(117, 118),
                                        }),
                                        right: Box::new(Expr {
                                            kind: ExprKind::Ident("x".into()),
                                            span: sp(119, 120),
                                        }),
                                    },
                                    span: sp(121, 122),
                                },
                                span: sp(123, 124),
                            }],
                            span: sp(125, 126),
                        },
                        span: sp(127, 128),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(129, 130),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Ident("acc".into()),
                                    span: sp(131, 132),
                                },
                                Expr {
                                    kind: ExprKind::Int(30),
                                    span: sp(133, 134),
                                },
                            ],
                        },
                        span: sp(135, 136),
                    }),
                ],
                span: sp(137, 138),
            },
            span: sp(139, 140),
        };

        let mut checked = empty_checked(Program {
            items: vec![
                Item::Enum(enum_decl),
                Item::Fn(helper),
                Item::Test(test_decl),
            ],
        });
        checked.enums.insert(
            "Status".into(),
            EnumInfo {
                name: "Status".into(),
                type_params: vec![],
                variants: vec![
                    VariantInfo {
                        name: "Active".into(),
                        fields: vec![],
                    },
                    VariantInfo {
                        name: "Code".into(),
                        fields: vec![("val".into(), Type::Int)],
                    },
                ],
            },
        );
        checked.functions.insert(
            "helper".into(),
            FnSig {
                name: "helper".into(),
                type_params: vec![],
                self_mode: None,
                params: vec![],
                ret: Type::Int,
                err: None,
                uses: ["Clock".to_string()].into_iter().collect(),
            },
        );
        checked
            .node_types
            .insert((69, 70), Type::Enum("Status".into()));
        checked
            .node_types
            .insert((71, 72), Type::Enum("Status".into()));
        checked.node_types.insert((89, 90), Type::Int);
        checked.node_types.insert((91, 92), Type::Int);
        checked
            .node_types
            .insert((105, 106), Type::List(Box::new(Type::Int)));
        checked
            .node_types
            .insert((107, 108), Type::List(Box::new(Type::Int)));

        let c = generate_c(&checked, true);
        let (code, stdout, _) = compile_and_run_c(&c, "enum_with");
        assert_eq!(code, 0);
        assert!(stdout.contains("[PASS] enum while for_list with_restore"));
    }

    #[test]
    fn test_fallible_main_exits_nonzero_on_fail() {
        let err_decl = ErrorDecl {
            is_pub: false,
            name: "Boom".into(),
            variants: vec![Variant {
                name: "Kaboom".into(),
                fields: vec![],
                span: sp(1, 2),
            }],
            span: sp(3, 4),
        };
        let main_fn = FnDecl {
            is_pub: false,
            name: "main".into(),
            type_params: vec![],
            params: vec![],
            ret_type: None,
            err_type: Some(TypeExpr::Named {
                name: "Boom".into(),
                args: vec![],
                span: sp(5, 6),
            }),
            uses: vec![],
            requires: vec![],
            ensures: vec![],
            body: Block {
                stmts: vec![Stmt::Fail {
                    value: Expr {
                        kind: ExprKind::Field {
                            base: Box::new(Expr {
                                kind: ExprKind::Ident("Boom".into()),
                                span: sp(7, 8),
                            }),
                            name: "Kaboom".into(),
                        },
                        span: sp(9, 10),
                    },
                    span: sp(11, 12),
                }],
                span: sp(13, 14),
            },
            span: sp(15, 16),
        };
        let mut checked = empty_checked(Program {
            items: vec![Item::ErrorDecl(err_decl), Item::Fn(main_fn)],
        });
        checked.errors.insert(
            "Boom".into(),
            EnumInfo {
                name: "Boom".into(),
                type_params: vec![],
                variants: vec![VariantInfo {
                    name: "Kaboom".into(),
                    fields: vec![],
                }],
            },
        );
        checked.functions.insert(
            "main".into(),
            FnSig {
                name: "main".into(),
                type_params: vec![],
                self_mode: None,
                params: vec![],
                ret: Type::Unit,
                err: Some(Type::Error("Boom".into())),
                uses: BTreeSet::new(),
            },
        );

        let c = generate_c(&checked, false);
        let (code, _, stderr) = compile_and_run_c(&c, "fallible_main");
        assert_eq!(code, 1);
        assert!(stderr.contains("Boom.Kaboom"));
    }

    // -------------------------------------------------------------------------
    // v0.2 Tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_v02_deterministic_rc_string_loop_flat_memory() {
        // 1,000,000-iteration loop building & dropping strings and lists with O(1) memory
        let test_decl = TestDecl {
            name: "1M string loop zero leaks".into(),
            body: Block {
                stmts: vec![
                    Stmt::Let {
                        name: "acc".into(),
                        mutable: true,
                        ty: Some(TypeExpr::Named {
                            name: "Str".into(),
                            args: vec![],
                            span: sp(1, 2),
                        }),
                        value: Expr {
                            kind: ExprKind::Str("init".into()),
                            span: sp(3, 4),
                        },
                        span: sp(5, 6),
                    },
                    Stmt::For {
                        var: "i".into(),
                        iter: ForIter::Range {
                            start: Expr {
                                kind: ExprKind::Int(0),
                                span: sp(7, 8),
                            },
                            end: Expr {
                                kind: ExprKind::Int(1_000_000),
                                span: sp(9, 10),
                            },
                            inclusive: false,
                        },
                        body: Block {
                            stmts: vec![
                                Stmt::Let {
                                    name: "s".into(),
                                    mutable: false,
                                    ty: None,
                                    value: Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Add,
                                            left: Box::new(Expr {
                                                kind: ExprKind::Str("  item_".into()),
                                                span: sp(11, 12),
                                            }),
                                            right: Box::new(Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr {
                                                        kind: ExprKind::Field {
                                                            base: Box::new(Expr {
                                                                kind: ExprKind::Ident("Int".into()),
                                                                span: sp(13, 14),
                                                            }),
                                                            name: "to_str".into(),
                                                        },
                                                        span: sp(15, 16),
                                                    }),
                                                    type_args: vec![],
                                                    args: vec![Expr {
                                                        kind: ExprKind::Ident("i".into()),
                                                        span: sp(17, 18),
                                                    }],
                                                },
                                                span: sp(19, 20),
                                            }),
                                        },
                                        span: sp(21, 22),
                                    },
                                    span: sp(23, 24),
                                },
                                Stmt::Let {
                                    name: "t".into(),
                                    mutable: false,
                                    ty: None,
                                    value: Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Field {
                                                    base: Box::new(Expr {
                                                        kind: ExprKind::Ident("s".into()),
                                                        span: sp(25, 26),
                                                    }),
                                                    name: "trim".into(),
                                                },
                                                span: sp(27, 28),
                                            }),
                                            type_args: vec![],
                                            args: vec![],
                                        },
                                        span: sp(29, 30),
                                    },
                                    span: sp(31, 32),
                                },
                                Stmt::Assign {
                                    target: Expr {
                                        kind: ExprKind::Ident("acc".into()),
                                        span: sp(33, 34),
                                    },
                                    value: Expr {
                                        kind: ExprKind::Binary {
                                            op: BinOp::Add,
                                            left: Box::new(Expr {
                                                kind: ExprKind::Ident("t".into()),
                                                span: sp(35, 36),
                                            }),
                                            right: Box::new(Expr {
                                                kind: ExprKind::Str("!".into()),
                                                span: sp(37, 38),
                                            }),
                                        },
                                        span: sp(39, 40),
                                    },
                                    span: sp(41, 42),
                                },
                            ],
                            span: sp(43, 44),
                        },
                        span: sp(45, 46),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(47, 48),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Ident("acc".into()),
                                    span: sp(49, 50),
                                },
                                Expr {
                                    kind: ExprKind::Str("item_999999!".into()),
                                    span: sp(51, 52),
                                },
                            ],
                        },
                        span: sp(53, 54),
                    }),
                ],
                span: sp(55, 56),
            },
            span: sp(57, 58),
        };

        let mut checked = empty_checked(Program {
            items: vec![Item::Test(test_decl)],
        });
        checked.node_types.insert((5, 6), Type::Str);
        checked.node_types.insert((19, 20), Type::Str);
        checked.node_types.insert((21, 22), Type::Str);
        checked.node_types.insert((23, 24), Type::Str);
        checked.node_types.insert((29, 30), Type::Str);
        checked.node_types.insert((31, 32), Type::Str);
        checked.node_types.insert((39, 40), Type::Str);

        let c = generate_c(&checked, true);
        assert!(c.contains("mn_drop_MnStr"));
        assert!(c.contains("__atomic_sub_fetch"));
        let (code, stdout, _) = compile_and_run_c_o3_pthread(&c, "rc_loop_1m");
        assert_eq!(code, 0);
        assert!(stdout.contains("[PASS] 1M string loop zero leaks"));
    }

    #[test]
    fn test_v02_int32_and_byte() {
        let test_decl = TestDecl {
            name: "int32 and byte".into(),
            body: Block {
                stmts: vec![
                    Stmt::Let {
                        name: "a".into(),
                        mutable: false,
                        ty: Some(TypeExpr::Named {
                            name: "Int32".into(),
                            args: vec![],
                            span: sp(1, 2),
                        }),
                        value: Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident("Int32".into()),
                                    span: sp(3, 4),
                                }),
                                type_args: vec![],
                                args: vec![Expr {
                                    kind: ExprKind::Int(100),
                                    span: sp(5, 6),
                                }],
                            },
                            span: sp(7, 8),
                        },
                        span: sp(9, 10),
                    },
                    Stmt::Let {
                        name: "b".into(),
                        mutable: false,
                        ty: Some(TypeExpr::Named {
                            name: "Byte".into(),
                            args: vec![],
                            span: sp(11, 12),
                        }),
                        value: Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Ident("Byte".into()),
                                    span: sp(13, 14),
                                }),
                                type_args: vec![],
                                args: vec![Expr {
                                    kind: ExprKind::Int(255),
                                    span: sp(15, 16),
                                }],
                            },
                            span: sp(17, 18),
                        },
                        span: sp(19, 20),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(21, 22),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                base: Box::new(Expr {
                                                    kind: ExprKind::Ident("Int32".into()),
                                                    span: sp(23, 24),
                                                }),
                                                name: "to_int".into(),
                                            },
                                            span: sp(25, 26),
                                        }),
                                        type_args: vec![],
                                        args: vec![Expr {
                                            kind: ExprKind::Ident("a".into()),
                                            span: sp(27, 28),
                                        }],
                                    },
                                    span: sp(29, 30),
                                },
                                Expr {
                                    kind: ExprKind::Int(100),
                                    span: sp(31, 32),
                                },
                            ],
                        },
                        span: sp(33, 34),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(35, 36),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                base: Box::new(Expr {
                                                    kind: ExprKind::Ident("Byte".into()),
                                                    span: sp(37, 38),
                                                }),
                                                name: "to_str".into(),
                                            },
                                            span: sp(39, 40),
                                        }),
                                        type_args: vec![],
                                        args: vec![Expr {
                                            kind: ExprKind::Ident("b".into()),
                                            span: sp(41, 42),
                                        }],
                                    },
                                    span: sp(43, 44),
                                },
                                Expr {
                                    kind: ExprKind::Str("255".into()),
                                    span: sp(45, 46),
                                },
                            ],
                        },
                        span: sp(47, 48),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert".into()),
                                span: sp(49, 50),
                            }),
                            type_args: vec![],
                            args: vec![Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            base: Box::new(Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr {
                                                        kind: ExprKind::Field {
                                                            base: Box::new(Expr {
                                                                kind: ExprKind::Ident("Int32".into()),
                                                                span: sp(51, 52),
                                                            }),
                                                            name: "parse".into(),
                                                        },
                                                        span: sp(53, 54),
                                                    }),
                                                    type_args: vec![],
                                                    args: vec![Expr {
                                                        kind: ExprKind::Str("-42".into()),
                                                        span: sp(55, 56),
                                                    }],
                                                },
                                                span: sp(57, 58),
                                            }),
                                            name: "is_ok".into(),
                                        },
                                        span: sp(59, 60),
                                    }),
                                    type_args: vec![],
                                    args: vec![],
                                },
                                span: sp(61, 62),
                            }],
                        },
                        span: sp(63, 64),
                    }),
                ],
                span: sp(65, 66),
            },
            span: sp(67, 68),
        };

        let mut checked = empty_checked(Program {
            items: vec![Item::Test(test_decl)],
        });
        checked.node_types.insert((7, 8), Type::Int32);
        checked.node_types.insert((9, 10), Type::Int32);
        checked.node_types.insert((17, 18), Type::Byte);
        checked.node_types.insert((19, 20), Type::Byte);
        checked.node_types.insert((29, 30), Type::Int);
        checked.node_types.insert((43, 44), Type::Str);
        checked.node_types.insert(
            (57, 58),
            Type::Result(Box::new(Type::Int32), Box::new(Type::Str)),
        );

        let c = generate_c(&checked, true);
        assert!(c.contains("int32_t"));
        assert!(c.contains("uint8_t"));
        assert!(c.contains("mn_int32_parse"));
        let (code, stdout, _) = compile_and_run_c_o3_pthread(&c, "int32_byte");
        assert_eq!(code, 0);
        assert!(stdout.contains("[PASS] int32 and byte"));
    }

    #[test]
    fn test_v02_oop_impl_trait_and_monomorphized_generics() {
        let counter_struct = StructDecl {
            is_pub: true,
            name: "Counter".into(),
            type_params: vec![],
            fields: vec![Field {
                name: "val".into(),
                ty: TypeExpr::Named {
                    name: "Int".into(),
                    args: vec![],
                    span: sp(1, 2),
                },
                span: sp(3, 4),
            }],
            span: sp(5, 6),
        };
        let trait_decl = TraitDecl {
            is_pub: true,
            name: "ReadVal".into(),
            methods: vec![TraitMethod {
                name: "get".into(),
                params: vec![Param {
                    name: "self".into(),
                    is_mut: false,
                    ty: TypeExpr::Named {
                        name: "Self".into(),
                        args: vec![],
                        span: sp(7, 8),
                    },
                    span: sp(9, 10),
                }],
                ret_type: Some(TypeExpr::Named {
                    name: "Int".into(),
                    args: vec![],
                    span: sp(11, 12),
                }),
                err_type: None,
                uses: vec![],
                span: sp(13, 14),
            }],
            span: sp(15, 16),
        };
        let impl_counter = ImplDecl {
            type_params: vec![],
            trait_name: None,
            target: TypeExpr::Named {
                name: "Counter".into(),
                args: vec![],
                span: sp(17, 18),
            },
            methods: vec![
                FnDecl {
                    is_pub: true,
                    name: "new".into(),
                    type_params: vec![],
                    params: vec![Param {
                        name: "v".into(),
                        is_mut: false,
                        ty: TypeExpr::Named {
                            name: "Int".into(),
                            args: vec![],
                            span: sp(19, 20),
                        },
                        span: sp(21, 22),
                    }],
                    ret_type: Some(TypeExpr::Named {
                        name: "Counter".into(),
                        args: vec![],
                        span: sp(23, 24),
                    }),
                    err_type: None,
                    uses: vec![],
                    requires: vec![],
                    ensures: vec![],
                    body: Block {
                        stmts: vec![Stmt::Expr(Expr {
                            kind: ExprKind::StructLit {
                                name: "Counter".into(),
                                type_args: vec![],
                                fields: vec![(
                                    "val".into(),
                                    Expr {
                                        kind: ExprKind::Ident("v".into()),
                                        span: sp(25, 26),
                                    },
                                )],
                            },
                            span: sp(27, 28),
                        })],
                        span: sp(29, 30),
                    },
                    span: sp(31, 32),
                },
                FnDecl {
                    is_pub: true,
                    name: "inc".into(),
                    type_params: vec![],
                    params: vec![
                        Param {
                            name: "self".into(),
                            is_mut: true,
                            ty: TypeExpr::Named {
                                name: "Counter".into(),
                                args: vec![],
                                span: sp(33, 34),
                            },
                            span: sp(35, 36),
                        },
                        Param {
                            name: "by".into(),
                            is_mut: false,
                            ty: TypeExpr::Named {
                                name: "Int".into(),
                                args: vec![],
                                span: sp(37, 38),
                            },
                            span: sp(39, 40),
                        },
                    ],
                    ret_type: None,
                    err_type: None,
                    uses: vec![],
                    requires: vec![],
                    ensures: vec![],
                    body: Block {
                        stmts: vec![Stmt::Assign {
                            target: Expr {
                                kind: ExprKind::Field {
                                    base: Box::new(Expr {
                                        kind: ExprKind::Ident("self".into()),
                                        span: sp(41, 42),
                                    }),
                                    name: "val".into(),
                                },
                                span: sp(43, 44),
                            },
                            value: Expr {
                                kind: ExprKind::Binary {
                                    op: BinOp::Add,
                                    left: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            base: Box::new(Expr {
                                                kind: ExprKind::Ident("self".into()),
                                                span: sp(45, 46),
                                            }),
                                            name: "val".into(),
                                        },
                                        span: sp(47, 48),
                                    }),
                                    right: Box::new(Expr {
                                        kind: ExprKind::Ident("by".into()),
                                        span: sp(49, 50),
                                    }),
                                },
                                span: sp(51, 52),
                            },
                            span: sp(53, 54),
                        }],
                        span: sp(55, 56),
                    },
                    span: sp(57, 58),
                },
            ],
            span: sp(59, 60),
        };
        let impl_trait = ImplDecl {
            type_params: vec![],
            trait_name: Some("ReadVal".into()),
            target: TypeExpr::Named {
                name: "Counter".into(),
                args: vec![],
                span: sp(61, 62),
            },
            methods: vec![FnDecl {
                is_pub: true,
                name: "get".into(),
                type_params: vec![],
                params: vec![Param {
                    name: "self".into(),
                    is_mut: false,
                    ty: TypeExpr::Named {
                        name: "Counter".into(),
                        args: vec![],
                        span: sp(63, 64),
                    },
                    span: sp(65, 66),
                }],
                ret_type: Some(TypeExpr::Named {
                    name: "Int".into(),
                    args: vec![],
                    span: sp(67, 68),
                }),
                err_type: None,
                uses: vec![],
                requires: vec![],
                ensures: vec![],
                body: Block {
                    stmts: vec![Stmt::Expr(Expr {
                        kind: ExprKind::Field {
                            base: Box::new(Expr {
                                kind: ExprKind::Ident("self".into()),
                                span: sp(69, 70),
                            }),
                            name: "val".into(),
                        },
                        span: sp(71, 72),
                    })],
                    span: sp(73, 74),
                },
                span: sp(75, 76),
            }],
            span: sp(77, 78),
        };

        let box_struct = StructDecl {
            is_pub: true,
            name: "Box".into(),
            type_params: vec![TypeParam {
                name: "T".into(),
                bound: None,
                span: sp(79, 80),
            }],
            fields: vec![Field {
                name: "item".into(),
                ty: TypeExpr::Named {
                    name: "T".into(),
                    args: vec![],
                    span: sp(81, 82),
                },
                span: sp(83, 84),
            }],
            span: sp(85, 86),
        };
        let id_fn = FnDecl {
            is_pub: true,
            name: "id".into(),
            type_params: vec![TypeParam {
                name: "T".into(),
                bound: None,
                span: sp(87, 88),
            }],
            params: vec![Param {
                name: "x".into(),
                is_mut: false,
                ty: TypeExpr::Named {
                    name: "T".into(),
                    args: vec![],
                    span: sp(89, 90),
                },
                span: sp(91, 92),
            }],
            ret_type: Some(TypeExpr::Named {
                name: "T".into(),
                args: vec![],
                span: sp(93, 94),
            }),
            err_type: None,
            uses: vec![],
            requires: vec![],
            ensures: vec![],
            body: Block {
                stmts: vec![Stmt::Let {
                    name: "copy".into(),
                    mutable: false,
                    ty: Some(TypeExpr::Named {
                        name: "T".into(),
                        args: vec![],
                        span: sp(95, 96),
                    }),
                    value: Expr {
                        kind: ExprKind::Ident("x".into()),
                        span: sp(97, 98),
                    },
                    span: sp(99, 100),
                },
                Stmt::Expr(Expr {
                    kind: ExprKind::Ident("copy".into()),
                    span: sp(101, 102),
                })],
                span: sp(103, 104),
            },
            span: sp(105, 106),
        };

        let test_decl = TestDecl {
            name: "oop and generics".into(),
            body: Block {
                stmts: vec![
                    Stmt::Let {
                        name: "c".into(),
                        mutable: true,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Field {
                                        base: Box::new(Expr {
                                            kind: ExprKind::Ident("Counter".into()),
                                            span: sp(111, 112),
                                        }),
                                        name: "new".into(),
                                    },
                                    span: sp(113, 114),
                                }),
                                type_args: vec![],
                                args: vec![Expr {
                                    kind: ExprKind::Int(10),
                                    span: sp(115, 116),
                                }],
                            },
                            span: sp(117, 118),
                        },
                        span: sp(119, 120),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Field {
                                    base: Box::new(Expr {
                                        kind: ExprKind::Ident("c".into()),
                                        span: sp(121, 122),
                                    }),
                                    name: "inc".into(),
                                },
                                span: sp(123, 124),
                            }),
                            type_args: vec![],
                            args: vec![Expr {
                                kind: ExprKind::Int(5),
                                span: sp(125, 126),
                            }],
                        },
                        span: sp(127, 128),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(129, 130),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                base: Box::new(Expr {
                                                    kind: ExprKind::Ident("c".into()),
                                                    span: sp(131, 132),
                                                }),
                                                name: "get".into(),
                                            },
                                            span: sp(133, 134),
                                        }),
                                        type_args: vec![],
                                        args: vec![],
                                    },
                                    span: sp(135, 136),
                                },
                                Expr {
                                    kind: ExprKind::Int(15),
                                    span: sp(137, 138),
                                },
                            ],
                        },
                        span: sp(139, 140),
                    }),
                    Stmt::Let {
                        name: "bx".into(),
                        mutable: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::StructLit {
                                name: "Box".into(),
                                type_args: vec![TypeExpr::Named {
                                    name: "Int".into(),
                                    args: vec![],
                                    span: sp(141, 142),
                                }],
                                fields: vec![(
                                    "item".into(),
                                    Expr {
                                        kind: ExprKind::Call {
                                            callee: Box::new(Expr {
                                                kind: ExprKind::Ident("id".into()),
                                                span: sp(143, 144),
                                            }),
                                            type_args: vec![],
                                            args: vec![Expr {
                                                kind: ExprKind::Int(99),
                                                span: sp(145, 146),
                                            }],
                                        },
                                        span: sp(147, 148),
                                    },
                                )],
                            },
                            span: sp(149, 150),
                        },
                        span: sp(151, 152),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(153, 154),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Field {
                                        base: Box::new(Expr {
                                            kind: ExprKind::Ident("bx".into()),
                                            span: sp(155, 156),
                                        }),
                                        name: "item".into(),
                                    },
                                    span: sp(157, 158),
                                },
                                Expr {
                                    kind: ExprKind::Int(99),
                                    span: sp(159, 160),
                                },
                            ],
                        },
                        span: sp(161, 162),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(163, 164),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Ident("id".into()),
                                            span: sp(165, 166),
                                        }),
                                        type_args: vec![],
                                        args: vec![Expr {
                                            kind: ExprKind::Str("hello".into()),
                                            span: sp(167, 168),
                                        }],
                                    },
                                    span: sp(169, 170),
                                },
                                Expr {
                                    kind: ExprKind::Str("hello".into()),
                                    span: sp(171, 172),
                                },
                            ],
                        },
                        span: sp(173, 174),
                    }),
                ],
                span: sp(175, 176),
            },
            span: sp(177, 178),
        };

        let mut checked = empty_checked(Program {
            items: vec![
                Item::Struct(counter_struct),
                Item::Trait(trait_decl),
                Item::Impl(impl_counter),
                Item::Impl(impl_trait),
                Item::Struct(box_struct),
                Item::Fn(id_fn),
                Item::Test(test_decl),
            ],
        });
        checked.structs.insert(
            "Counter".into(),
            StructInfo {
                name: "Counter".into(),
                type_params: vec![],
                fields: vec![("val".into(), Type::Int)],
            },
        );
        checked.structs.insert(
            "Box".into(),
            StructInfo {
                name: "Box".into(),
                type_params: vec![("T".into(), None)],
                fields: vec![("item".into(), Type::TypeParam("T".into()))],
            },
        );
        checked.methods.insert(
            ("Counter".into(), "new".into()),
            FnSig {
                name: "new".into(),
                type_params: vec![],
                self_mode: None,
                params: vec![("v".into(), Type::Int)],
                ret: Type::Struct("Counter".into()),
                err: None,
                uses: BTreeSet::new(),
            },
        );
        checked.methods.insert(
            ("Counter".into(), "inc".into()),
            FnSig {
                name: "inc".into(),
                type_params: vec![],
                self_mode: Some(SelfMode::Mut),
                params: vec![("by".into(), Type::Int)],
                ret: Type::Unit,
                err: None,
                uses: BTreeSet::new(),
            },
        );
        checked.methods.insert(
            ("Counter".into(), "get".into()),
            FnSig {
                name: "get".into(),
                type_params: vec![],
                self_mode: Some(SelfMode::Borrow),
                params: vec![],
                ret: Type::Int,
                err: None,
                uses: BTreeSet::new(),
            },
        );
        checked.functions.insert(
            "id".into(),
            FnSig {
                name: "id".into(),
                type_params: vec![("T".into(), None)],
                self_mode: None,
                params: vec![("x".into(), Type::TypeParam("T".into()))],
                ret: Type::TypeParam("T".into()),
                err: None,
                uses: BTreeSet::new(),
            },
        );
        checked
            .method_targets
            .insert((117, 118), ("Counter".into(), "new".into()));
        checked
            .method_targets
            .insert((127, 128), ("Counter".into(), "inc".into()));
        checked
            .method_targets
            .insert((135, 136), ("Counter".into(), "get".into()));
        checked.generic_calls.insert((147, 148), vec![Type::Int]);
        checked.generic_calls.insert((149, 150), vec![Type::Int]);
        checked.generic_calls.insert((169, 170), vec![Type::Str]);
        checked.node_types.insert((97, 98), Type::TypeParam("T".into()));
        checked.node_types.insert((99, 100), Type::TypeParam("T".into()));
        checked.node_types.insert((101, 102), Type::TypeParam("T".into()));
        checked
            .node_types
            .insert((117, 118), Type::Struct("Counter".into()));
        checked
            .node_types
            .insert((119, 120), Type::Struct("Counter".into()));
        checked.node_types.insert((135, 136), Type::Int);
        checked
            .node_types
            .insert((149, 150), Type::GenericStruct("Box".into(), vec![Type::Int]));
        checked
            .node_types
            .insert((151, 152), Type::GenericStruct("Box".into(), vec![Type::Int]));
        checked.node_types.insert((169, 170), Type::Str);

        let c = generate_c(&checked, true);
        assert!(c.contains("mn_method_Counter_new"));
        assert!(c.contains("mn_method_Counter_inc(MnS_Counter* _self"));
        assert!(c.contains("mn_method_Counter_get(MnS_Counter _self)"));
        assert!(c.contains("MnS_Box_int64_t"));
        assert!(c.contains("mn_fn_id__int64_t"));
        assert!(c.contains("mn_fn_id__MnStr"));

        let (code, stdout, _) = compile_and_run_c_o3_pthread(&c, "oop_generics");
        assert_eq!(code, 0);
        assert!(stdout.contains("[PASS] oop and generics"));
    }

    #[test]
    fn test_v02_map_and_set_value_semantics() {
        let map_ty = Type::Map(Box::new(Type::Str), Box::new(Type::Int));
        let set_ty = Type::Set(Box::new(Type::Str));

        let test_decl = TestDecl {
            name: "map and set value semantics".into(),
            body: Block {
                stmts: vec![
                    Stmt::Let {
                        name: "m".into(),
                        mutable: true,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Field {
                                        base: Box::new(Expr {
                                            kind: ExprKind::Ident("Map".into()),
                                            span: sp(1, 2),
                                        }),
                                        name: "new".into(),
                                    },
                                    span: sp(3, 4),
                                }),
                                type_args: vec![],
                                args: vec![],
                            },
                            span: sp(5, 6),
                        },
                        span: sp(7, 8),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Field {
                                    base: Box::new(Expr {
                                        kind: ExprKind::Ident("m".into()),
                                        span: sp(9, 10),
                                    }),
                                    name: "set".into(),
                                },
                                span: sp(11, 12),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Str("alpha".into()),
                                    span: sp(13, 14),
                                },
                                Expr {
                                    kind: ExprKind::Int(10),
                                    span: sp(15, 16),
                                },
                            ],
                        },
                        span: sp(17, 18),
                    }),
                    Stmt::Let {
                        name: "m2".into(),
                        mutable: true,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Ident("m".into()),
                            span: sp(19, 20),
                        },
                        span: sp(21, 22),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Field {
                                    base: Box::new(Expr {
                                        kind: ExprKind::Ident("m2".into()),
                                        span: sp(23, 24),
                                    }),
                                    name: "set".into(),
                                },
                                span: sp(25, 26),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Str("beta".into()),
                                    span: sp(27, 28),
                                },
                                Expr {
                                    kind: ExprKind::Int(20),
                                    span: sp(29, 30),
                                },
                            ],
                        },
                        span: sp(31, 32),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(33, 34),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                base: Box::new(Expr {
                                                    kind: ExprKind::Ident("m".into()),
                                                    span: sp(35, 36),
                                                }),
                                                name: "len".into(),
                                            },
                                            span: sp(37, 38),
                                        }),
                                        type_args: vec![],
                                        args: vec![],
                                    },
                                    span: sp(39, 40),
                                },
                                Expr {
                                    kind: ExprKind::Int(1),
                                    span: sp(41, 42),
                                },
                            ],
                        },
                        span: sp(43, 44),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(45, 46),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::NullCoalesce {
                                        expr: Box::new(Expr {
                                            kind: ExprKind::Call {
                                                callee: Box::new(Expr {
                                                    kind: ExprKind::Field {
                                                        base: Box::new(Expr {
                                                            kind: ExprKind::Ident("m2".into()),
                                                            span: sp(47, 48),
                                                        }),
                                                        name: "get".into(),
                                                    },
                                                    span: sp(49, 50),
                                                }),
                                                type_args: vec![],
                                                args: vec![Expr {
                                                    kind: ExprKind::Str("beta".into()),
                                                    span: sp(51, 52),
                                                }],
                                            },
                                            span: sp(53, 54),
                                        }),
                                        fallback: Box::new(Expr {
                                            kind: ExprKind::Int(0),
                                            span: sp(55, 56),
                                        }),
                                    },
                                    span: sp(57, 58),
                                },
                                Expr {
                                    kind: ExprKind::Int(20),
                                    span: sp(59, 60),
                                },
                            ],
                        },
                        span: sp(61, 62),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert".into()),
                                span: sp(63, 64),
                            }),
                            type_args: vec![],
                            args: vec![Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            base: Box::new(Expr {
                                                kind: ExprKind::Ident("m2".into()),
                                                span: sp(65, 66),
                                            }),
                                            name: "remove".into(),
                                        },
                                        span: sp(67, 68),
                                    }),
                                    type_args: vec![],
                                    args: vec![Expr {
                                        kind: ExprKind::Str("alpha".into()),
                                        span: sp(69, 70),
                                    }],
                                },
                                span: sp(71, 72),
                            }],
                        },
                        span: sp(73, 74),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(75, 76),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                base: Box::new(Expr {
                                                    kind: ExprKind::Call {
                                                        callee: Box::new(Expr {
                                                            kind: ExprKind::Field {
                                                                base: Box::new(Expr {
                                                                    kind: ExprKind::Ident("m2".into()),
                                                                    span: sp(77, 78),
                                                                }),
                                                                name: "keys".into(),
                                                            },
                                                            span: sp(79, 80),
                                                        }),
                                                        type_args: vec![],
                                                        args: vec![],
                                                    },
                                                    span: sp(81, 82),
                                                }),
                                                name: "len".into(),
                                            },
                                            span: sp(83, 84),
                                        }),
                                        type_args: vec![],
                                        args: vec![],
                                    },
                                    span: sp(85, 86),
                                },
                                Expr {
                                    kind: ExprKind::Int(1),
                                    span: sp(87, 88),
                                },
                            ],
                        },
                        span: sp(89, 90),
                    }),
                    Stmt::Let {
                        name: "s".into(),
                        mutable: true,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Field {
                                        base: Box::new(Expr {
                                            kind: ExprKind::Ident("Set".into()),
                                            span: sp(91, 92),
                                        }),
                                        name: "new".into(),
                                    },
                                    span: sp(93, 94),
                                }),
                                type_args: vec![],
                                args: vec![],
                            },
                            span: sp(95, 96),
                        },
                        span: sp(97, 98),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert".into()),
                                span: sp(99, 100),
                            }),
                            type_args: vec![],
                            args: vec![Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            base: Box::new(Expr {
                                                kind: ExprKind::Ident("s".into()),
                                                span: sp(101, 102),
                                            }),
                                            name: "insert".into(),
                                        },
                                        span: sp(103, 104),
                                    }),
                                    type_args: vec![],
                                    args: vec![Expr {
                                        kind: ExprKind::Str("x".into()),
                                        span: sp(105, 106),
                                    }],
                                },
                                span: sp(107, 108),
                            }],
                        },
                        span: sp(109, 110),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert".into()),
                                span: sp(111, 112),
                            }),
                            type_args: vec![],
                            args: vec![Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            base: Box::new(Expr {
                                                kind: ExprKind::Ident("s".into()),
                                                span: sp(113, 114),
                                            }),
                                            name: "has".into(),
                                        },
                                        span: sp(115, 116),
                                    }),
                                    type_args: vec![],
                                    args: vec![Expr {
                                        kind: ExprKind::Str("x".into()),
                                        span: sp(117, 118),
                                    }],
                                },
                                span: sp(119, 120),
                            }],
                        },
                        span: sp(121, 122),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert_eq".into()),
                                span: sp(123, 124),
                            }),
                            type_args: vec![],
                            args: vec![
                                Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                base: Box::new(Expr {
                                                    kind: ExprKind::Ident("s".into()),
                                                    span: sp(125, 126),
                                                }),
                                                name: "len".into(),
                                            },
                                            span: sp(127, 128),
                                        }),
                                        type_args: vec![],
                                        args: vec![],
                                    },
                                    span: sp(129, 130),
                                },
                                Expr {
                                    kind: ExprKind::Int(1),
                                    span: sp(131, 132),
                                },
                            ],
                        },
                        span: sp(133, 134),
                    }),
                ],
                span: sp(135, 136),
            },
            span: sp(137, 138),
        };

        let mut checked = empty_checked(Program {
            items: vec![Item::Test(test_decl)],
        });
        checked.node_types.insert((5, 6), map_ty.clone());
        checked.node_types.insert((7, 8), map_ty.clone());
        checked.node_types.insert((19, 20), map_ty.clone());
        checked.node_types.insert((21, 22), map_ty);
        checked
            .node_types
            .insert((53, 54), Type::Option(Box::new(Type::Int)));
        checked.node_types.insert((57, 58), Type::Int);
        checked
            .node_types
            .insert((81, 82), Type::List(Box::new(Type::Str)));
        checked.node_types.insert((95, 96), set_ty.clone());
        checked.node_types.insert((97, 98), set_ty);

        let c = generate_c(&checked, true);
        assert!(c.contains("MnMap_MnStr_int64_t"));
        assert!(c.contains("MnSet_MnStr"));
        let (code, stdout, _) = compile_and_run_c_o3_pthread(&c, "map_set");
        assert_eq!(code, 0);
        assert!(stdout.contains("[PASS] map and set value semantics"));
    }

    #[test]
    fn test_v02_json_encode_decode_with_distinct_refinement() {
        let port_alias = TypeAliasDecl {
            is_pub: false,
            name: "Port".into(),
            distinct: true,
            base: TypeExpr::Named {
                name: "Int".into(),
                args: vec![],
                span: sp(1, 2),
            },
            refinement: Some(Refinement::Range {
                min: 1,
                max: 65535,
                inclusive: true,
                span: sp(3, 4),
            }),
            span: sp(5, 6),
        };
        let cfg_struct = StructDecl {
            is_pub: false,
            name: "Cfg".into(),
            type_params: vec![],
            fields: vec![
                Field {
                    name: "host".into(),
                    ty: TypeExpr::Named {
                        name: "Str".into(),
                        args: vec![],
                        span: sp(7, 8),
                    },
                    span: sp(9, 10),
                },
                Field {
                    name: "port".into(),
                    ty: TypeExpr::Named {
                        name: "Port".into(),
                        args: vec![],
                        span: sp(11, 12),
                    },
                    span: sp(13, 14),
                },
                Field {
                    name: "tags".into(),
                    ty: TypeExpr::Named {
                        name: "List".into(),
                        args: vec![TypeExpr::Named {
                            name: "Str".into(),
                            args: vec![],
                            span: sp(15, 16),
                        }],
                        span: sp(17, 18),
                    },
                    span: sp(19, 20),
                },
                Field {
                    name: "note".into(),
                    ty: TypeExpr::Named {
                        name: "Option".into(),
                        args: vec![TypeExpr::Named {
                            name: "Str".into(),
                            args: vec![],
                            span: sp(21, 22),
                        }],
                        span: sp(23, 24),
                    },
                    span: sp(25, 26),
                },
            ],
            span: sp(27, 28),
        };

        let test_decl = TestDecl {
            name: "json encode decode".into(),
            body: Block {
                stmts: vec![
                    Stmt::Let {
                        name: "c".into(),
                        mutable: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::StructLit {
                                name: "Cfg".into(),
                                type_args: vec![],
                                fields: vec![
                                    (
                                        "host".into(),
                                        Expr {
                                            kind: ExprKind::Str("localhost".into()),
                                            span: sp(29, 30),
                                        },
                                    ),
                                    (
                                        "port".into(),
                                        Expr {
                                            kind: ExprKind::Call {
                                                callee: Box::new(Expr {
                                                    kind: ExprKind::Ident("Port".into()),
                                                    span: sp(31, 32),
                                                }),
                                                type_args: vec![],
                                                args: vec![Expr {
                                                    kind: ExprKind::Int(8080),
                                                    span: sp(33, 34),
                                                }],
                                            },
                                            span: sp(35, 36),
                                        },
                                    ),
                                    (
                                        "tags".into(),
                                        Expr {
                                            kind: ExprKind::List(vec![Expr {
                                                kind: ExprKind::Str("api".into()),
                                                span: sp(37, 38),
                                            }]),
                                            span: sp(39, 40),
                                        },
                                    ),
                                    (
                                        "note".into(),
                                        Expr {
                                            kind: ExprKind::Ident("None".into()),
                                            span: sp(41, 42),
                                        },
                                    ),
                                ],
                            },
                            span: sp(43, 44),
                        },
                        span: sp(45, 46),
                    },
                    Stmt::Let {
                        name: "raw".into(),
                        mutable: false,
                        ty: None,
                        value: Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(Expr {
                                    kind: ExprKind::Field {
                                        base: Box::new(Expr {
                                            kind: ExprKind::Ident("Json".into()),
                                            span: sp(47, 48),
                                        }),
                                        name: "encode".into(),
                                    },
                                    span: sp(49, 50),
                                }),
                                type_args: vec![],
                                args: vec![Expr {
                                    kind: ExprKind::Ident("c".into()),
                                    span: sp(51, 52),
                                }],
                            },
                            span: sp(53, 54),
                        },
                        span: sp(55, 56),
                    },
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert".into()),
                                span: sp(57, 58),
                            }),
                            type_args: vec![],
                            args: vec![Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            base: Box::new(Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr {
                                                        kind: ExprKind::Field {
                                                            base: Box::new(Expr {
                                                                kind: ExprKind::Ident("Json".into()),
                                                                span: sp(59, 60),
                                                            }),
                                                            name: "decode".into(),
                                                        },
                                                        span: sp(61, 62),
                                                    }),
                                                    type_args: vec![TypeExpr::Named {
                                                        name: "Cfg".into(),
                                                        args: vec![],
                                                        span: sp(63, 64),
                                                    }],
                                                    args: vec![Expr {
                                                        kind: ExprKind::Ident("raw".into()),
                                                        span: sp(65, 66),
                                                    }],
                                                },
                                                span: sp(67, 68),
                                            }),
                                            name: "is_ok".into(),
                                        },
                                        span: sp(69, 70),
                                    }),
                                    type_args: vec![],
                                    args: vec![],
                                },
                                span: sp(71, 72),
                            }],
                        },
                        span: sp(73, 74),
                    }),
                    Stmt::Expr(Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Ident("assert".into()),
                                span: sp(75, 76),
                            }),
                            type_args: vec![],
                            args: vec![Expr {
                                kind: ExprKind::Call {
                                    callee: Box::new(Expr {
                                        kind: ExprKind::Field {
                                            base: Box::new(Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr {
                                                        kind: ExprKind::Field {
                                                            base: Box::new(Expr {
                                                                kind: ExprKind::Ident("Json".into()),
                                                                span: sp(77, 78),
                                                            }),
                                                            name: "decode".into(),
                                                        },
                                                        span: sp(79, 80),
                                                    }),
                                                    type_args: vec![TypeExpr::Named {
                                                        name: "Cfg".into(),
                                                        args: vec![],
                                                        span: sp(81, 82),
                                                    }],
                                                    args: vec![Expr {
                                                        kind: ExprKind::Str("{\"host\":\"x\",\"port\":70000,\"tags\":[]}".into()),
                                                        span: sp(83, 84),
                                                    }],
                                                },
                                                span: sp(85, 86),
                                            }),
                                            name: "is_err".into(),
                                        },
                                        span: sp(87, 88),
                                    }),
                                    type_args: vec![],
                                    args: vec![],
                                },
                                span: sp(89, 90),
                            }],
                        },
                        span: sp(91, 92),
                    }),
                ],
                span: sp(93, 94),
            },
            span: sp(95, 96),
        };

        let mut checked = empty_checked(Program {
            items: vec![
                Item::TypeAlias(port_alias),
                Item::Struct(cfg_struct),
                Item::Test(test_decl),
            ],
        });
        checked.type_aliases.insert(
            "Port".into(),
            TypeAliasInfo {
                name: "Port".into(),
                distinct: true,
                base: Type::Int,
                refinement: Some(Refinement::Range {
                    min: 1,
                    max: 65535,
                    inclusive: true,
                    span: sp(3, 4),
                }),
            },
        );
        checked.structs.insert(
            "Cfg".into(),
            StructInfo {
                name: "Cfg".into(),
                type_params: vec![],
                fields: vec![
                    ("host".into(), Type::Str),
                    ("port".into(), Type::Distinct("Port".into())),
                    ("tags".into(), Type::List(Box::new(Type::Str))),
                    ("note".into(), Type::Option(Box::new(Type::Str))),
                ],
            },
        );
        checked.json_types.insert(Type::Struct("Cfg".into()));
        checked
            .node_types
            .insert((35, 36), Type::Distinct("Port".into()));
        checked
            .node_types
            .insert((39, 40), Type::List(Box::new(Type::Str)));
        checked
            .node_types
            .insert((41, 42), Type::Option(Box::new(Type::Str)));
        checked
            .node_types
            .insert((43, 44), Type::Struct("Cfg".into()));
        checked
            .node_types
            .insert((45, 46), Type::Struct("Cfg".into()));
        checked
            .node_types
            .insert((51, 52), Type::Struct("Cfg".into()));
        checked.node_types.insert((53, 54), Type::Str);
        checked.node_types.insert((55, 56), Type::Str);
        checked.node_types.insert(
            (67, 68),
            Type::Result(Box::new(Type::Struct("Cfg".into())), Box::new(Type::Str)),
        );
        checked.node_types.insert(
            (85, 86),
            Type::Result(Box::new(Type::Struct("Cfg".into())), Box::new(Type::Str)),
        );

        let c = generate_c(&checked, true);
        assert!(c.contains("mn_json_encode_St_Cfg"));
        assert!(c.contains("mn_json_decode_St_Cfg"));
        let (code, stdout, _) = compile_and_run_c_o3_pthread(&c, "json_codec");
        assert_eq!(code, 0);
        assert!(stdout.contains("[PASS] json encode decode"));
    }

    #[test]
    fn test_v02_net_mock_and_scope_spawn_pthreads() {
        let worker_fn = FnDecl {
            is_pub: false,
            name: "fetch_len".into(),
            type_params: vec![],
            params: vec![Param {
                name: "url".into(),
                is_mut: false,
                ty: TypeExpr::Named {
                    name: "Str".into(),
                    args: vec![],
                    span: sp(1, 2),
                },
                span: sp(3, 4),
            }],
            ret_type: Some(TypeExpr::Named {
                name: "Int".into(),
                args: vec![],
                span: sp(5, 6),
            }),
            err_type: None,
            uses: vec!["Net".into()],
            requires: vec![],
            ensures: vec![],
            body: Block {
                stmts: vec![Stmt::Let {
                    name: "res".into(),
                    mutable: false,
                    ty: None,
                    value: Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(Expr {
                                kind: ExprKind::Field {
                                    base: Box::new(Expr {
                                        kind: ExprKind::Ident("Net".into()),
                                        span: sp(7, 8),
                                    }),
                                    name: "http_get".into(),
                                },
                                span: sp(9, 10),
                            }),
                            type_args: vec![],
                            args: vec![Expr {
                                kind: ExprKind::Ident("url".into()),
                                span: sp(11, 12),
                            }],
                        },
                        span: sp(13, 14),
                    },
                    span: sp(15, 16),
                },
                Stmt::Expr(Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(Expr {
                            kind: ExprKind::Ident("res".into()),
                            span: sp(17, 18),
                        }),
                        arms: vec![
                            MatchArm {
                                pattern: Pattern::Variant {
                                    enum_name: Some("Result".into()),
                                    variant_name: "Ok".into(),
                                    bindings: vec![Pattern::Ident("body".into(), sp(19, 20))],
                                    span: sp(21, 22),
                                },
                                body: Expr {
                                    kind: ExprKind::Call {
                                        callee: Box::new(Expr {
                                            kind: ExprKind::Field {
                                                base: Box::new(Expr {
                                                    kind: ExprKind::Ident("body".into()),
                                                    span: sp(23, 24),
                                                }),
                                                name: "len".into(),
                                            },
                                            span: sp(25, 26),
                                        }),
                                        type_args: vec![],
                                        args: vec![],
                                    },
                                    span: sp(27, 28),
                                },
                                span: sp(29, 30),
                            },
                            MatchArm {
                                pattern: Pattern::Variant {
                                    enum_name: Some("Result".into()),
                                    variant_name: "Err".into(),
                                    bindings: vec![Pattern::Wildcard(sp(31, 32))],
                                    span: sp(33, 34),
                                },
                                body: Expr {
                                    kind: ExprKind::Int(-1),
                                    span: sp(35, 36),
                                },
                                span: sp(37, 38),
                            },
                        ],
                    },
                    span: sp(39, 40),
                })],
                span: sp(41, 42),
            },
            span: sp(43, 44),
        };

        let test_decl = TestDecl {
            name: "net mock and scope spawn".into(),
            body: Block {
                stmts: vec![Stmt::Expr(Expr {
                    kind: ExprKind::With {
                        overrides: vec![CapOverride {
                            cap: "Net".into(),
                            method: "mock".into(),
                            args: vec![
                                Expr {
                                    kind: ExprKind::Str("http://example.com/ok".into()),
                                    span: sp(45, 46),
                                },
                                Expr {
                                    kind: ExprKind::Str("hello".into()),
                                    span: sp(47, 48),
                                },
                            ],
                            span: sp(49, 50),
                        }],
                        body: Block {
                            stmts: vec![Stmt::Expr(Expr {
                                kind: ExprKind::Scope {
                                    body: Block {
                                        stmts: vec![
                                            Stmt::Let {
                                                name: "t1".into(),
                                                mutable: false,
                                                ty: None,
                                                value: Expr {
                                                    kind: ExprKind::Spawn {
                                                        expr: Box::new(Expr {
                                                            kind: ExprKind::Call {
                                                                callee: Box::new(Expr {
                                                                    kind: ExprKind::Ident("fetch_len".into()),
                                                                    span: sp(51, 52),
                                                                }),
                                                                type_args: vec![],
                                                                args: vec![Expr {
                                                                    kind: ExprKind::Str("http://example.com/ok".into()),
                                                                    span: sp(53, 54),
                                                                }],
                                                            },
                                                            span: sp(55, 56),
                                                        }),
                                                    },
                                                    span: sp(57, 58),
                                                },
                                                span: sp(59, 60),
                                            },
                                            // Second task intentionally left unjoined to test auto-join on scope exit!
                                            Stmt::Let {
                                                name: "t2".into(),
                                                mutable: false,
                                                ty: None,
                                                value: Expr {
                                                    kind: ExprKind::Spawn {
                                                        expr: Box::new(Expr {
                                                            kind: ExprKind::Call {
                                                                callee: Box::new(Expr {
                                                                    kind: ExprKind::Ident("fetch_len".into()),
                                                                    span: sp(61, 62),
                                                                }),
                                                                type_args: vec![],
                                                                args: vec![Expr {
                                                                    kind: ExprKind::Str("http://example.com/ok".into()),
                                                                    span: sp(63, 64),
                                                                }],
                                                            },
                                                            span: sp(65, 66),
                                                        }),
                                                    },
                                                    span: sp(67, 68),
                                                },
                                                span: sp(69, 70),
                                            },
                                            Stmt::Expr(Expr {
                                                kind: ExprKind::Call {
                                                    callee: Box::new(Expr {
                                                        kind: ExprKind::Ident("assert_eq".into()),
                                                        span: sp(71, 72),
                                                    }),
                                                    type_args: vec![],
                                                    args: vec![
                                                        Expr {
                                                            kind: ExprKind::Call {
                                                                callee: Box::new(Expr {
                                                                    kind: ExprKind::Field {
                                                                        base: Box::new(Expr {
                                                                            kind: ExprKind::Ident("t1".into()),
                                                                            span: sp(73, 74),
                                                                        }),
                                                                        name: "join".into(),
                                                                    },
                                                                    span: sp(75, 76),
                                                                }),
                                                                type_args: vec![],
                                                                args: vec![],
                                                            },
                                                            span: sp(77, 78),
                                                        },
                                                        Expr {
                                                            kind: ExprKind::Int(5),
                                                            span: sp(79, 80),
                                                        },
                                                    ],
                                                },
                                                span: sp(81, 82),
                                            }),
                                        ],
                                        span: sp(83, 84),
                                    },
                                },
                                span: sp(85, 86),
                            })],
                            span: sp(87, 88),
                        },
                    },
                    span: sp(89, 90),
                })],
                span: sp(91, 92),
            },
            span: sp(93, 94),
        };

        let mut checked = empty_checked(Program {
            items: vec![
                Item::Import(ImportDecl {
                    path: "unused.mon".into(),
                    alias: None,
                    span: sp(95, 96),
                }),
                Item::Fn(worker_fn),
                Item::Test(test_decl),
            ],
        });
        checked.functions.insert(
            "fetch_len".into(),
            FnSig {
                name: "fetch_len".into(),
                type_params: vec![],
                self_mode: None,
                params: vec![("url".into(), Type::Str)],
                ret: Type::Int,
                err: None,
                uses: ["Net".to_string()].into_iter().collect(),
            },
        );
        checked.node_types.insert(
            (13, 14),
            Type::Result(Box::new(Type::Str), Box::new(Type::Str)),
        );
        checked.node_types.insert(
            (15, 16),
            Type::Result(Box::new(Type::Str), Box::new(Type::Str)),
        );
        checked.node_types.insert((23, 24), Type::Str);
        checked.node_types.insert((27, 28), Type::Int);
        checked.node_types.insert((39, 40), Type::Int);
        checked
            .node_types
            .insert((57, 58), Type::Task(Box::new(Type::Int)));
        checked
            .node_types
            .insert((59, 60), Type::Task(Box::new(Type::Int)));
        checked
            .node_types
            .insert((67, 68), Type::Task(Box::new(Type::Int)));
        checked
            .node_types
            .insert((69, 70), Type::Task(Box::new(Type::Int)));
        checked.node_types.insert((77, 78), Type::Int);

        let c = generate_c(&checked, true);
        assert!(c.contains("#include <pthread.h>"));
        assert!(c.contains("#include <sys/socket.h>"));
        assert!(c.contains("mn_net_http_get"));
        assert!(c.contains("mn_net_http_post"));
        assert!(c.contains("_mn_scope_cleanup"));

        let (code, stdout, _) = compile_and_run_c_o3_pthread(&c, "net_scope_spawn");
        assert_eq!(code, 0);
        assert!(stdout.contains("[PASS] net mock and scope spawn"));
    }
}
