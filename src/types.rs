use std::collections::{BTreeSet, HashMap};

use crate::ast::{Program, Refinement};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Type {
    Int,
    Float,
    Bool,
    Str,
    Unit,
    List(Box<Type>),
    Option(Box<Type>),
    Result(Box<Type>, Box<Type>),
    Distinct(String),
    Struct(String),
    Enum(String),
    Error(String),
    Unknown,
}

impl Type {
    pub fn display_name(&self) -> String {
        match self {
            Type::Int => "Int".into(),
            Type::Float => "Float".into(),
            Type::Bool => "Bool".into(),
            Type::Str => "Str".into(),
            Type::Unit => "Unit".into(),
            Type::List(t) => format!("List[{}]", t.display_name()),
            Type::Option(t) => format!("Option[{}]", t.display_name()),
            Type::Result(ok, err) => format!("Result[{}, {}]", ok.display_name(), err.display_name()),
            Type::Distinct(n) | Type::Struct(n) | Type::Enum(n) | Type::Error(n) => n.clone(),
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
    pub variants: Vec<VariantInfo>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnSig {
    pub name: String,
    pub params: Vec<(String, Type)>,
    pub ret: Type,
    pub err: Option<Type>,
    pub uses: BTreeSet<String>,
}

#[derive(Debug, Clone)]
pub struct CheckedProgram {
    pub program: Program,
    pub type_aliases: HashMap<String, TypeAliasInfo>,
    pub structs: HashMap<String, StructInfo>,
    pub enums: HashMap<String, EnumInfo>,
    pub errors: HashMap<String, EnumInfo>,
    pub functions: HashMap<String, FnSig>,
    /// Resolved expression / binding / pattern types keyed by `(span.start, span.end)`
    pub node_types: HashMap<(usize, usize), Type>,
    /// Resolved error types for fallible call/expr spans `(span.start, span.end)`
    pub node_errors: HashMap<(usize, usize), Type>,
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
