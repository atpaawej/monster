use std::collections::{BTreeSet, HashMap, HashSet};

use crate::ast::{Program, Refinement};

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Type {
    Int,
    Int32,
    Byte,
    Float,
    Bool,
    Str,
    Unit,
    DbConn,
    TcpConn,
    TcpListener,
    List(Box<Type>),
    Tuple(Vec<Type>),
    Map(Box<Type>, Box<Type>),
    Set(Box<Type>),
    Option(Box<Type>),
    Result(Box<Type>, Box<Type>),
    Task(Box<Type>),
    Fn {
        params: Vec<Type>,
        ret: Box<Type>,
    },
    Distinct(String),
    Struct(String),
    GenericStruct(String, Vec<Type>),
    Enum(String),
    GenericEnum(String, Vec<Type>),
    Error(String),
    TypeParam(String),
    Unknown,
}

impl Type {
    pub fn display_name(&self) -> String {
        match self {
            Type::Int => "Int".into(),
            Type::Int32 => "Int32".into(),
            Type::Byte => "Byte".into(),
            Type::Float => "Float".into(),
            Type::Bool => "Bool".into(),
            Type::Str => "Str".into(),
            Type::Unit => "Unit".into(),
            Type::DbConn => "DbConn".into(),
            Type::TcpConn => "TcpConn".into(),
            Type::TcpListener => "TcpListener".into(),
            Type::List(t) => format!("List[{}]", t.display_name()),
            Type::Tuple(elems) => {
                let ps: Vec<String> = elems.iter().map(|e| e.display_name()).collect();
                format!("({})", ps.join(", "))
            }
            Type::Map(k, v) => format!("Map[{}, {}]", k.display_name(), v.display_name()),
            Type::Set(t) => format!("Set[{}]", t.display_name()),
            Type::Option(t) => format!("Option[{}]", t.display_name()),
            Type::Result(ok, err) => format!("Result[{}, {}]", ok.display_name(), err.display_name()),
            Type::Task(t) => format!("Task[{}]", t.display_name()),
            Type::Fn { params, ret } => {
                let ps: Vec<String> = params.iter().map(|p| p.display_name()).collect();
                format!("fn({}) -> {}", ps.join(", "), ret.display_name())
            }
            Type::Distinct(n) | Type::Struct(n) | Type::Enum(n) | Type::Error(n) | Type::TypeParam(n) => {
                n.clone()
            }
            Type::GenericStruct(n, args) | Type::GenericEnum(n, args) => {
                let ps: Vec<String> = args.iter().map(|a| a.display_name()).collect();
                format!("{}[{}]", n, ps.join(", "))
            }
            Type::Unknown => "<unknown>".into(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeAliasInfo {
    pub name: String,
    pub distinct: bool,
    pub base: Type,
    pub refinement: Option<Refinement>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructInfo {
    pub name: String,
    pub type_params: Vec<(String, Option<String>)>,
    pub fields: Vec<(String, Type)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantInfo {
    pub name: String,
    pub fields: Vec<(String, Type)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumInfo {
    pub name: String,
    pub type_params: Vec<(String, Option<String>)>,
    pub variants: Vec<VariantInfo>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelfMode {
    Borrow,
    Mut,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnSig {
    pub name: String,
    pub type_params: Vec<(String, Option<String>)>,
    pub self_mode: Option<SelfMode>,
    pub params: Vec<(String, Type)>,
    pub ret: Type,
    pub err: Option<Type>,
    pub uses: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternFnSig {
    pub name: String,
    pub c_name: String,
    pub params: Vec<(String, Type)>,
    pub ret: Type,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitInfo {
    pub name: String,
    pub methods: Vec<FnSig>,
}

pub type SpanKey = (u32, usize, usize);

#[derive(Debug, Clone)]
pub struct CheckedProgram {
    pub program: Program,
    pub type_aliases: HashMap<String, TypeAliasInfo>,
    pub structs: HashMap<String, StructInfo>,
    pub enums: HashMap<String, EnumInfo>,
    pub errors: HashMap<String, EnumInfo>,
    pub traits: HashMap<String, TraitInfo>,
    pub trait_impls: HashSet<(String, String)>,
    /// Methods keyed by `(TypeName, MethodName)`
    pub methods: HashMap<(String, String), FnSig>,
    pub functions: HashMap<String, FnSig>,
    pub extern_fns: HashMap<String, ExternFnSig>,
    /// Resolved expression / binding / pattern types keyed by `(span.file_id, span.start, span.end)`
    pub node_types: HashMap<SpanKey, Type>,
    /// Resolved error types for fallible call/expr spans `(span.file_id, span.start, span.end)`
    pub node_errors: HashMap<SpanKey, Type>,
    /// Resolved concrete type arguments for generic function or struct calls keyed by `(span.file_id, span.start, span.end)`
    pub generic_calls: HashMap<SpanKey, Vec<Type>>,
    /// Resolved `(TypeName, MethodName)` for `impl`/`trait` method calls keyed by `(span.file_id, span.start, span.end)`
    pub method_targets: HashMap<SpanKey, (String, String)>,
    /// Captured `(var_name, Type)` for closure expressions keyed by `(span.file_id, span.start, span.end)`
    pub closure_captures: HashMap<SpanKey, Vec<(String, Type)>>,
    /// Concrete types passed to `Json.encode` or `Json.decode[T]`
    pub json_types: BTreeSet<Type>,
    pub needs_sqlite: bool,
    pub needs_tls: bool,
    pub needs_pthread: bool,
    pub needs_zlib: bool,
}

impl CheckedProgram {
    pub fn resolve_base_type(&self, ty: &Type) -> Type {
        let mut cur = ty.clone();
        for _ in 0..16 {
            if let Type::Distinct(name) = &cur {
                if let Some(info) = self.type_aliases.get(name) {
                    cur = info.base.clone();
                    continue;
                }
            }
            break;
        }
        cur
    }
}
