use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use crate::ast::{
    BinOp, Block, CapOverride, Expr, ExprKind, FnDecl, ForIter, Item, Pattern, RefineTarget,
    Refinement, Stmt, TestDecl, TypeExpr, UnaryOp,
};
use crate::span::Span;
use crate::types::{CheckedProgram, EnumInfo, FnSig, StructInfo, Type, TypeAliasInfo};

pub fn generate_c(checked: &CheckedProgram, test_mode: bool) -> String {
    let mut cg = Codegen::new(checked, test_mode);
    cg.generate()
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum TypeKey {
    Struct(String),
    Enum(String),
    Error(String),
    Option(Type),
    Result(Type, Type),
    Try(Type, Type),
}

struct Codegen<'a> {
    checked: &'a CheckedProgram,
    test_mode: bool,
    out: String,
    lists: BTreeMap<String, Type>,
    options: BTreeMap<String, Type>,
    results: BTreeMap<String, (Type, Type)>,
    tries: BTreeMap<String, (Type, Type)>,
    has_list_cache: HashMap<Type, bool>,
}

impl<'a> Codegen<'a> {
    fn new(checked: &'a CheckedProgram, test_mode: bool) -> Self {
        Self {
            checked,
            test_mode,
            out: String::with_capacity(8192),
            lists: BTreeMap::new(),
            options: BTreeMap::new(),
            results: BTreeMap::new(),
            tries: BTreeMap::new(),
            has_list_cache: HashMap::new(),
        }
    }

    fn generate(&mut self) -> String {
        self.collect_all_types();
        self.emit_prelude();
        self.emit_forward_type_decls();
        self.emit_enum_tags();
        self.emit_list_struct_defs();
        self.emit_composite_type_defs();
        self.emit_clone_and_list_helpers();
        self.emit_refinement_parsers();
        self.emit_stdlib_helpers();
        self.emit_fn_forward_decls();
        self.emit_fn_defs();
        if self.test_mode {
            self.emit_test_fns();
        }
        self.emit_main();
        std::mem::take(&mut self.out)
    }

    fn canonical_type(&self, ty: &Type) -> Type {
        let resolved = self.checked.resolve_base_type(ty);
        match resolved {
            Type::List(inner) => Type::List(Box::new(self.canonical_type(&inner))),
            Type::Option(inner) => Type::Option(Box::new(self.canonical_type(&inner))),
            Type::Result(ok, err) => Type::Result(
                Box::new(self.canonical_type(&ok)),
                Box::new(self.canonical_type(&err)),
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

    fn c_type_id(&self, ty: &Type) -> String {
        match self.canonical_type(ty) {
            Type::Int => "int64_t".to_string(),
            Type::Float => "double".to_string(),
            Type::Bool => "bool".to_string(),
            Type::Str => "MnStr".to_string(),
            Type::Unit | Type::Unknown => "uint8_t".to_string(),
            Type::Struct(name) => format!("MnS_{}", sanitize_ident(&name)),
            Type::Enum(name) => format!("MnE_{}", sanitize_ident(&name)),
            Type::Error(name) => format!("MnErr_{}", sanitize_ident(&name)),
            Type::List(inner) => format!("MnList_{}", self.c_type_id(&inner)),
            Type::Option(inner) => format!("MnOpt_{}", self.c_type_id(&inner)),
            Type::Result(ok, err) => {
                format!("MnRes_{}_{}", self.c_type_id(&ok), self.c_type_id(&err))
            }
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

    fn zero_init(&self, ty: &Type) -> &'static str {
        match self.canonical_type(ty) {
            Type::Int | Type::Unit | Type::Unknown => "0",
            Type::Float => "0.0",
            Type::Bool => "false",
            Type::Str
            | Type::Struct(_)
            | Type::Enum(_)
            | Type::Error(_)
            | Type::List(_)
            | Type::Option(_)
            | Type::Result(_, _)
            | Type::Distinct(_) => "{0}",
        }
    }

    fn type_contains_list(&mut self, ty: &Type) -> bool {
        let canon = self.canonical_type(ty);
        if let Some(&cached) = self.has_list_cache.get(&canon) {
            return cached;
        }
        let mut visiting = HashSet::new();
        let res = self.type_contains_list_rec(&canon, &mut visiting);
        self.has_list_cache.insert(canon, res);
        res
    }

    fn type_contains_list_rec(&self, ty: &Type, visiting: &mut HashSet<Type>) -> bool {
        let canon = self.canonical_type(ty);
        if let Some(&cached) = self.has_list_cache.get(&canon) {
            return cached;
        }
        if !visiting.insert(canon.clone()) {
            return false;
        }
        let res = match &canon {
            Type::List(_) => true,
            Type::Option(inner) => self.type_contains_list_rec(inner, visiting),
            Type::Result(ok, err) => {
                self.type_contains_list_rec(ok, visiting)
                    || self.type_contains_list_rec(err, visiting)
            }
            Type::Struct(name) => self
                .checked
                .structs
                .get(name)
                .map(|s| {
                    s.fields
                        .iter()
                        .any(|(_, fty)| self.type_contains_list_rec(fty, visiting))
                })
                .unwrap_or(false),
            Type::Enum(name) => self
                .checked
                .enums
                .get(name)
                .map(|e| {
                    e.variants.iter().any(|v| {
                        v.fields
                            .iter()
                            .any(|(_, fty)| self.type_contains_list_rec(fty, visiting))
                    })
                })
                .unwrap_or(false),
            Type::Error(name) => self
                .checked
                .errors
                .get(name)
                .map(|e| {
                    e.variants.iter().any(|v| {
                        v.fields
                            .iter()
                            .any(|(_, fty)| self.type_contains_list_rec(fty, visiting))
                    })
                })
                .unwrap_or(false),
            _ => false,
        };
        visiting.remove(&canon);
        res
    }

    fn register_type(&mut self, ty: &Type) {
        let canon = self.canonical_type(ty);
        match &canon {
            Type::List(inner) => {
                let id = self.c_type_id(inner);
                self.lists.insert(id.clone(), (**inner).clone());
                self.options.insert(id, (**inner).clone());
                self.register_type(inner);
            }
            Type::Option(inner) => {
                let id = self.c_type_id(inner);
                self.options.insert(id, (**inner).clone());
                self.register_type(inner);
            }
            Type::Result(ok, err) => {
                let id = format!("{}_{}", self.c_type_id(ok), self.c_type_id(err));
                self.results.insert(id, ((**ok).clone(), (**err).clone()));
                self.register_type(ok);
                self.register_type(err);
            }
            _ => {}
        }
    }

    fn resolve_type_expr(&self, te: &TypeExpr) -> Type {
        match te {
            TypeExpr::Unit(_) => Type::Unit,
            TypeExpr::Named { name, args, .. } => match name.as_str() {
                "Int" => Type::Int,
                "Float" => Type::Float,
                "Bool" => Type::Bool,
                "Str" => Type::Str,
                "Unit" => Type::Unit,
                "List" if args.len() == 1 => Type::List(Box::new(self.resolve_type_expr(&args[0]))),
                "Option" if args.len() == 1 => {
                    Type::Option(Box::new(self.resolve_type_expr(&args[0])))
                }
                "Result" if args.len() == 2 => Type::Result(
                    Box::new(self.resolve_type_expr(&args[0])),
                    Box::new(self.resolve_type_expr(&args[1])),
                ),
                other => {
                    if self.checked.structs.contains_key(other) {
                        Type::Struct(other.to_string())
                    } else if self.checked.enums.contains_key(other) {
                        Type::Enum(other.to_string())
                    } else if self.checked.errors.contains_key(other) {
                        Type::Error(other.to_string())
                    } else if self.checked.type_aliases.contains_key(other) {
                        Type::Distinct(other.to_string())
                    } else {
                        Type::Unknown
                    }
                }
            },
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

        let fn_sigs: Vec<FnSig> = self.checked.functions.values().cloned().collect();
        for sig in &fn_sigs {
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
            for (_, fty) in &s.fields {
                self.register_type(fty);
            }
        }

        let enums: Vec<EnumInfo> = self.checked.enums.values().cloned().collect();
        for e in &enums {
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

        // Also scan AST FnDecls in case a function isn't in `checked.functions`
        let items = self.checked.program.items.clone();
        for item in &items {
            if let Item::Fn(f) = item {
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
            }
        }
    }

    fn emit_prelude(&mut self) {
        let test_flag = if self.test_mode { "true" } else { "false" };
        let prelude = format!(
            r#"#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <time.h>

static const bool _mn_test_mode = {test_flag};
static bool _mn_current_test_failed = false;

static inline void _mn_fail_runtime(const char* _msg) {{
    fprintf(stderr, "%s\n", _msg);
    if (_mn_test_mode) {{
        _mn_current_test_failed = true;
    }} else {{
        exit(1);
    }}
}}

typedef struct {{
    const char* data;
    int64_t len;
}} MnStr;

static inline MnStr mn_str_lit(const char* _s, int64_t _len) {{
    MnStr _r;
    _r.data = _s ? _s : "";
    _r.len = _len;
    return _r;
}}

static inline bool mn_str_eq(MnStr _a, MnStr _b) {{
    if (_a.len != _b.len) return false;
    if (_a.len == 0) return true;
    return memcmp(_a.data, _b.data, (size_t)_a.len) == 0;
}}

static inline MnStr mn_str_concat(MnStr _a, MnStr _b) {{
    int64_t _total = _a.len + _b.len;
    char* _buf = (char*)malloc((size_t)_total + 1);
    if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    if (_a.len > 0) memcpy(_buf, _a.data, (size_t)_a.len);
    if (_b.len > 0) memcpy(_buf + _a.len, _b.data, (size_t)_b.len);
    _buf[_total] = '\0';
    return mn_str_lit(_buf, _total);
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
    char* _buf = (char*)malloc((size_t)_n + 1);
    if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    memcpy(_buf, _s.data + _start, (size_t)_n);
    _buf[_n] = '\0';
    return mn_str_lit(_buf, _n);
}}

static inline MnStr mn_int_to_str(int64_t _v) {{
    char* _buf = (char*)malloc(32);
    if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    int _n = snprintf(_buf, 32, "%lld", (long long)_v);
    return mn_str_lit(_buf, (int64_t)_n);
}}

static inline MnStr mn_float_to_str(double _v) {{
    char* _buf = (char*)malloc(64);
    if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    int _n = snprintf(_buf, 64, "%g", _v);
    return mn_str_lit(_buf, (int64_t)_n);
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
    if (_from.len <= 0 || _from.len > _s.len) return _s;
    int64_t _count = 0;
    for (int64_t _i = 0; _i <= _s.len - _from.len; ) {{
        if (memcmp(_s.data + _i, _from.data, (size_t)_from.len) == 0) {{
            _count++;
            _i += _from.len;
        }} else {{
            _i++;
        }}
    }}
    if (_count == 0) return _s;
    int64_t _new_len = _s.len + _count * (_to.len - _from.len);
    char* _buf = (char*)malloc((size_t)_new_len + 1);
    if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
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
    _buf[_new_len] = '\0';
    return mn_str_lit(_buf, _new_len);
}}

typedef struct MnOpt_MnStr MnOpt_MnStr;
struct MnOpt_MnStr {{
    bool is_some;
    MnStr val;
}};

typedef struct MnOpt_int64_t MnOpt_int64_t;
struct MnOpt_int64_t {{
    bool is_some;
    int64_t val;
}};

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
    int argc;
    char** argv;
}} MnCtx;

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

static inline void _mn_ctx_set_env(MnCtx* _ctx, MnStr _k, MnStr _v) {{
    for (int _i = 0; _i < _ctx->env_count; _i++) {{
        if (mn_str_eq(_ctx->env_keys[_i], _k)) {{
            _ctx->env_vals[_i] = _v;
            return;
        }}
    }}
    if (_ctx->env_count < 32) {{
        _ctx->env_keys[_ctx->env_count] = _k;
        _ctx->env_vals[_ctx->env_count] = _v;
        _ctx->env_count++;
    }}
}}

static inline MnOpt_MnStr mn_env_get(MnCtx* _ctx, MnStr _key) {{
    MnOpt_MnStr _r = {{0}};
    if (_ctx != NULL) {{
        for (int _i = _ctx->env_count - 1; _i >= 0; _i--) {{
            if (mn_str_eq(_ctx->env_keys[_i], _key)) {{
                _r.is_some = true;
                _r.val = _ctx->env_vals[_i];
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
    char* _vcopy = (char*)malloc(_vlen + 1);
    if (!_vcopy) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    memcpy(_vcopy, _val, _vlen + 1);
    _r.is_some = true;
    _r.val = mn_str_lit(_vcopy, (int64_t)_vlen);
    return _r;
}}

"#
        );
        self.out.push_str(&prelude);
    }

    fn emit_forward_type_decls(&mut self) {
        let mut names: BTreeSet<String> = BTreeSet::new();

        for name in self.checked.structs.keys() {
            names.insert(format!("MnS_{}", sanitize_ident(name)));
        }
        for name in self.checked.enums.keys() {
            names.insert(format!("MnE_{}", sanitize_ident(name)));
        }
        for name in self.checked.errors.keys() {
            names.insert(format!("MnErr_{}", sanitize_ident(name)));
        }
        for inner in self.lists.values() {
            names.insert(format!("MnList_{}", self.c_type_id(inner)));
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
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        for (name, info) in enums {
            self.emit_single_enum_tag(&name, &info, false);
        }

        let errors: BTreeMap<String, EnumInfo> = self
            .checked
            .errors
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        for (name, info) in errors {
            self.emit_single_enum_tag(&name, &info, true);
        }
    }

    fn emit_single_enum_tag(&mut self, name: &str, info: &EnumInfo, is_error: bool) {
        let sname = sanitize_ident(name);
        let tag_prefix = if is_error { "MnErrTag" } else { "MnTag" };
        let _ = writeln!(self.out, "typedef enum {{");
        if info.variants.is_empty() {
            let _ = writeln!(self.out, "    {}_{}_Empty = 0", tag_prefix, sname);
        } else {
            for (idx, v) in info.variants.iter().enumerate() {
                let comma = if idx + 1 < info.variants.len() { "," } else { "" };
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

    fn emit_list_struct_defs(&mut self) {
        let lists: Vec<Type> = self.lists.values().cloned().collect();
        for inner in lists {
            let inner_id = self.c_type_id(&inner);
            let inner_c = self.c_type(&inner);
            let _ = writeln!(
                self.out,
                "struct MnList_{inner_id} {{\n    {inner_c}* data;\n    int64_t len;\n    int64_t cap;\n}};\n"
            );
        }
    }

    fn emit_composite_type_defs(&mut self) {
        let mut all_keys: BTreeMap<String, TypeKey> = BTreeMap::new();
        for name in self.checked.structs.keys() {
            all_keys.insert(format!("1_S_{}", name), TypeKey::Struct(name.clone()));
        }
        for name in self.checked.enums.keys() {
            all_keys.insert(format!("2_E_{}", name), TypeKey::Enum(name.clone()));
        }
        for name in self.checked.errors.keys() {
            all_keys.insert(format!("3_Err_{}", name), TypeKey::Error(name.clone()));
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

        let mut visited = HashSet::new();
        for key in all_keys.into_values() {
            self.emit_composite_key_dfs(&key, &mut visited);
        }
    }

    fn type_to_dep_key(&self, ty: &Type) -> Option<TypeKey> {
        match self.canonical_type(ty) {
            Type::Struct(n) => Some(TypeKey::Struct(n)),
            Type::Enum(n) => Some(TypeKey::Enum(n)),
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
            // List[X] is already complete from emit_list_struct_defs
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
                if let Some(info) = self.checked.structs.get(name) {
                    for (_, fty) in &info.fields {
                        if let Some(dep) = self.type_to_dep_key(fty) {
                            deps.push(dep);
                        }
                    }
                }
            }
            TypeKey::Enum(name) => {
                if let Some(info) = self.checked.enums.get(name) {
                    for v in &info.variants {
                        for (_, fty) in &v.fields {
                            if let Some(dep) = self.type_to_dep_key(fty) {
                                deps.push(dep);
                            }
                        }
                    }
                }
            }
            TypeKey::Error(name) => {
                if let Some(info) = self.checked.errors.get(name) {
                    for v in &info.variants {
                        for (_, fty) in &v.fields {
                            if let Some(dep) = self.type_to_dep_key(fty) {
                                deps.push(dep);
                            }
                        }
                    }
                }
            }
            TypeKey::Option(inner) => {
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
                if let Some(info) = self.checked.structs.get(name).cloned() {
                    let sname = sanitize_ident(name);
                    let _ = writeln!(self.out, "struct MnS_{} {{", sname);
                    if info.fields.is_empty() {
                        let _ = writeln!(self.out, "    uint8_t _unit;");
                    } else {
                        for (fname, fty) in &info.fields {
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
            }
            TypeKey::Enum(name) => {
                if let Some(info) = self.checked.enums.get(name).cloned() {
                    self.emit_enum_struct_def(name, &info, false);
                }
            }
            TypeKey::Error(name) => {
                if let Some(info) = self.checked.errors.get(name).cloned() {
                    self.emit_enum_struct_def(name, &info, true);
                }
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
        }
    }

    fn emit_enum_struct_def(&mut self, name: &str, info: &EnumInfo, is_error: bool) {
        let sname = sanitize_ident(name);
        let struct_prefix = if is_error { "MnErr" } else { "MnE" };
        let tag_prefix = if is_error { "MnErrTag" } else { "MnTag" };
        let has_payload = info.variants.iter().any(|v| !v.fields.is_empty());

        let _ = writeln!(self.out, "struct {}_{} {{", struct_prefix, sname);
        let _ = writeln!(self.out, "    {}_{} tag;", tag_prefix, sname);
        if has_payload {
            let _ = writeln!(self.out, "    union {{");
            for v in &info.variants {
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

    fn emit_clone_and_list_helpers(&mut self) {
        // Collect all types that need a clone helper (anything containing a List).
        let mut clone_types: BTreeMap<String, Type> = BTreeMap::new();
        for name in self.checked.structs.keys().cloned().collect::<Vec<_>>() {
            let t = Type::Struct(name);
            if self.type_contains_list(&t) {
                clone_types.insert(self.c_type_id(&t), t);
            }
        }
        for name in self.checked.enums.keys().cloned().collect::<Vec<_>>() {
            let t = Type::Enum(name);
            if self.type_contains_list(&t) {
                clone_types.insert(self.c_type_id(&t), t);
            }
        }
        for name in self.checked.errors.keys().cloned().collect::<Vec<_>>() {
            let t = Type::Error(name);
            if self.type_contains_list(&t) {
                clone_types.insert(self.c_type_id(&t), t);
            }
        }
        for inner in self.options.values().cloned().collect::<Vec<_>>() {
            let t = Type::Option(Box::new(self.canonical_type(&inner)));
            if self.type_contains_list(&t) {
                clone_types.insert(self.c_type_id(&t), t);
            }
        }
        for (ok, err) in self.results.values().cloned().collect::<Vec<_>>() {
            let t = Type::Result(
                Box::new(self.canonical_type(&ok)),
                Box::new(self.canonical_type(&err)),
            );
            if self.type_contains_list(&t) {
                clone_types.insert(self.c_type_id(&t), t);
            }
        }

        // Forward declare all clone helpers and list helpers so recursive types work.
        for (id, t) in &clone_types {
            let ct = self.c_type(t);
            let _ = writeln!(self.out, "static inline {ct} mn_clone_{id}({ct} _v);");
        }
        let lists: Vec<Type> = self.lists.values().cloned().collect();
        for inner in &lists {
            let id = self.c_type_id(inner);
            let _ = writeln!(
                self.out,
                "static inline MnList_{id} mn_list_{id}_clone(MnList_{id} _l);"
            );
        }
        if !clone_types.is_empty() || !lists.is_empty() {
            self.out.push('\n');
        }

        // Emit mn_clone_<T> bodies for composite types containing lists
        for t in clone_types.into_values() {
            self.emit_clone_fn(&t);
        }

        // Emit mn_list_<T>_{new,clone,push,get,len}
        for inner in lists {
            let id = self.c_type_id(&inner);
            let ct = self.c_type(&inner);
            let opt_t = format!("MnOpt_{id}");
            let clone_elem = self.clone_expr(&inner, "_l.data[_i]");
            let clone_push = self.clone_expr(&inner, "_v");
            let clone_get = self.clone_expr(&inner, "_l.data[_i]");

            let _ = writeln!(
                self.out,
                r#"static inline MnList_{id} mn_list_{id}_new(void) {{
    MnList_{id} _l = {{ NULL, 0, 0 }};
    return _l;
}}

static inline MnList_{id} mn_list_{id}_clone(MnList_{id} _l) {{
    MnList_{id} _out = {{ NULL, _l.len, _l.len }};
    if (_l.len > 0) {{
        _out.data = ({ct}*)malloc((size_t)_l.len * sizeof({ct}));
        if (!_out.data) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
        for (int64_t _i = 0; _i < _l.len; _i++) {{
            _out.data[_i] = {clone_elem};
        }}
    }}
    return _out;
}}

static inline void mn_list_{id}_push(MnList_{id}* _l, {ct} _v) {{
    if (_l->len >= _l->cap) {{
        int64_t _ncap = (_l->cap == 0) ? 8 : (_l->cap * 2);
        {ct}* _ndata = ({ct}*)realloc(_l->data, (size_t)_ncap * sizeof({ct}));
        if (!_ndata) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
        _l->data = _ndata;
        _l->cap = _ncap;
    }}
    _l->data[_l->len++] = {clone_push};
}}

static inline {opt_t} mn_list_{id}_get(MnList_{id} _l, int64_t _i) {{
    {opt_t} _r = {{0}};
    if (_i < 0 || _i >= _l.len) {{
        _r.is_some = false;
        return _r;
    }}
    _r.is_some = true;
    _r.val = {clone_get};
    return _r;
}}

static inline int64_t mn_list_{id}_len(MnList_{id} _l) {{
    return _l.len;
}}
"#
            );
        }
    }

    fn clone_expr(&mut self, ty: &Type, expr: &str) -> String {
        let canon = self.canonical_type(ty);
        match &canon {
            Type::List(inner) => format!("mn_list_{}_clone({})", self.c_type_id(inner), expr),
            _ if self.type_contains_list(&canon) => {
                format!("mn_clone_{}({})", self.c_type_id(&canon), expr)
            }
            _ => expr.to_string(),
        }
    }

    fn emit_clone_fn(&mut self, ty: &Type) {
        let id = self.c_type_id(ty);
        let ct = self.c_type(ty);
        let _ = writeln!(self.out, "static inline {ct} mn_clone_{id}({ct} _v) {{");
        match self.canonical_type(ty) {
            Type::Struct(name) => {
                if let Some(info) = self.checked.structs.get(&name).cloned() {
                    for (fname, fty) in &info.fields {
                        if self.type_contains_list(fty) {
                            let sf = sanitize_ident(fname);
                            let cloned = self.clone_expr(fty, &format!("_v.mn_f_{sf}"));
                            let _ = writeln!(self.out, "    _v.mn_f_{sf} = {cloned};");
                        }
                    }
                }
            }
            Type::Enum(name) => {
                if let Some(info) = self.checked.enums.get(&name).cloned() {
                    self.emit_enum_clone_body(&name, &info, false);
                }
            }
            Type::Error(name) => {
                if let Some(info) = self.checked.errors.get(&name).cloned() {
                    self.emit_enum_clone_body(&name, &info, true);
                }
            }
            Type::Option(inner) => {
                let cloned = self.clone_expr(&inner, "_v.val");
                let _ = writeln!(self.out, "    if (_v.is_some) {{ _v.val = {cloned}; }}");
            }
            Type::Result(ok, err) => {
                let ok_cloned = self.clone_expr(&ok, "_v.val.ok");
                let err_cloned = self.clone_expr(&err, "_v.val.err");
                let _ = writeln!(
                    self.out,
                    "    if (!_v.is_err) {{ _v.val.ok = {ok_cloned}; }} else {{ _v.val.err = {err_cloned}; }}"
                );
            }
            _ => {}
        }
        let _ = writeln!(self.out, "    return _v;\n}}\n");
    }

    fn emit_enum_clone_body(&mut self, name: &str, info: &EnumInfo, is_error: bool) {
        let sname = sanitize_ident(name);
        let tag_prefix = if is_error { "MnErrTag" } else { "MnTag" };
        let _ = writeln!(self.out, "    switch (_v.tag) {{");
        for v in &info.variants {
            let vname = sanitize_ident(&v.name);
            let has_list_field = v.fields.iter().any(|(_, fty)| self.type_contains_list(fty));
            if !has_list_field {
                continue;
            }
            let _ = writeln!(self.out, "        case {tag_prefix}_{sname}_{vname}:");
            for (fname, fty) in &v.fields {
                if self.type_contains_list(fty) {
                    let sf = sanitize_ident(fname);
                    let cloned = self.clone_expr(fty, &format!("_v.payload.{vname}.mn_f_{sf}"));
                    let _ = writeln!(
                        self.out,
                        "            _v.payload.{vname}.mn_f_{sf} = {cloned};"
                    );
                }
            }
            let _ = writeln!(self.out, "            break;");
        }
        let _ = writeln!(self.out, "        default: break;");
        let _ = writeln!(self.out, "    }}");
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
                        format!(
                            "(_v >= (double)({min_s}) && _v {upper_op} (double)({max_s}))"
                        )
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
            let _ = writeln!(
                self.out,
                r#"static inline {parse_res_name} mn_parse_{sname}({base_c} _v) {{
    {parse_res_name} _r = {{0}};
    if ({cond}) {{
        _r.is_err = false;
        _r.val.ok = _v;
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
        mn_list_MnStr_push(&_out, mn_str_lit(_ctx->argv[_i], (int64_t)_n));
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
            char* _buf = (char*)malloc((size_t)_seg_len + 1);
            if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
            if (_seg_len > 0) memcpy(_buf, _s.data + _start, (size_t)_seg_len);
            _buf[_seg_len] = '\0';
            mn_list_MnStr_push(&_out, mn_str_lit(_buf, _seg_len));
            _i += _sep.len;
            _start = _i;
        }} else {{
            _i++;
        }}
    }}
    int64_t _tail_len = _s.len - _start;
    if (_tail_len < 0) _tail_len = 0;
    char* _buf = (char*)malloc((size_t)_tail_len + 1);
    if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    if (_tail_len > 0) memcpy(_buf, _s.data + _start, (size_t)_tail_len);
    _buf[_tail_len] = '\0';
    mn_list_MnStr_push(&_out, mn_str_lit(_buf, _tail_len));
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
            char* _buf = (char*)malloc((size_t)_seg_len + 1);
            if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
            if (_seg_len > 0) memcpy(_buf, _s.data + _start, (size_t)_seg_len);
            _buf[_seg_len] = '\0';
            mn_list_MnStr_push(&_out, mn_str_lit(_buf, _seg_len));
            _start = _i + 1;
        }}
    }}
    if (_start < _s.len) {{
        int64_t _end = _s.len;
        if (_end > _start && _s.data[_end - 1] == '\r') _end--;
        int64_t _seg_len = _end - _start;
        char* _buf = (char*)malloc((size_t)_seg_len + 1);
        if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
        if (_seg_len > 0) memcpy(_buf, _s.data + _start, (size_t)_seg_len);
        _buf[_seg_len] = '\0';
        mn_list_MnStr_push(&_out, mn_str_lit(_buf, _seg_len));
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
    char* _buf = (char*)malloc((size_t)_sz + 1);
    if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    size_t _read = (_sz > 0) ? fread(_buf, 1, (size_t)_sz, _f) : 0;
    fclose(_f);
    _buf[_read] = '\0';
    _r.is_err = false;
    _r.val.ok = mn_str_lit(_buf, (int64_t)_read);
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
        _r.is_err = true;
        _r.val.err = mn_str_lit("empty integer string", 20);
        return _r;
    }}
    char* _buf = (char*)malloc((size_t)_t.len + 1);
    if (!_buf) {{ fprintf(stderr, "out of memory\n"); exit(1); }}
    memcpy(_buf, _t.data, (size_t)_t.len);
    _buf[_t.len] = '\0';
    char* _end = NULL;
    long long _val = strtoll(_buf, &_end, 10);
    bool _ok = (_end != _buf && *_end == '\0');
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
    }

    fn fn_sig_for_decl(&self, f: &FnDecl) -> FnSig {
        if let Some(sig) = self.checked.functions.get(&f.name) {
            return sig.clone();
        }
        FnSig {
            name: f.name.clone(),
            params: f
                .params
                .iter()
                .map(|p| (p.name.clone(), self.resolve_type_expr(&p.ty)))
                .collect(),
            ret: f
                .ret_type
                .as_ref()
                .map(|t| self.resolve_type_expr(t))
                .unwrap_or(Type::Unit),
            err: f.err_type.as_ref().map(|t| self.resolve_type_expr(t)),
            uses: f.uses.iter().cloned().collect(),
        }
    }

    fn fn_c_return_type(&self, sig: &FnSig) -> String {
        match &sig.err {
            Some(err) => self.c_try_type(&sig.ret, err),
            None => self.c_type(&sig.ret),
        }
    }

    fn fn_c_signature(&self, sig: &FnSig) -> String {
        let ret_c = self.fn_c_return_type(sig);
        let mut params = Vec::new();
        if !sig.uses.is_empty() {
            params.push("MnCtx* _ctx".to_string());
        }
        for (pname, pty) in &sig.params {
            params.push(format!("{} mn_v_{}", self.c_type(pty), sanitize_ident(pname)));
        }
        let param_str = if params.is_empty() {
            "void".to_string()
        } else {
            params.join(", ")
        };
        format!("{} mn_fn_{}({})", ret_c, sanitize_ident(&sig.name), param_str)
    }

    fn emit_fn_forward_decls(&mut self) {
        let mut fns = Vec::new();
        for item in &self.checked.program.items {
            if let Item::Fn(f) = item {
                fns.push(self.fn_sig_for_decl(f));
            }
        }
        for sig in fns {
            let decl = self.fn_c_signature(&sig);
            let _ = writeln!(self.out, "{};", decl);
        }
        self.out.push('\n');
    }

    fn emit_fn_defs(&mut self) {
        let items = self.checked.program.items.clone();
        for item in &items {
            if let Item::Fn(f) = item {
                self.emit_single_fn(f);
            }
        }
    }

    fn emit_single_fn(&mut self, f: &FnDecl) {
        let sig = self.fn_sig_for_decl(f);
        let header = self.fn_c_signature(&sig);
        let _ = writeln!(self.out, "{} {{", header);

        let mut fc = FnEmitter::new(self, sig.clone(), !sig.uses.is_empty(), f.ensures.clone());
        if !sig.uses.is_empty() {
            fc.emit_line("(void)_ctx;");
        }
        for (pname, pty) in &sig.params {
            let cvar = format!("mn_v_{}", sanitize_ident(pname));
            fc.emit_line(&format!("(void){};", cvar));
            fc.register_local(pname, cvar, pty.clone());
        }

        // Check requires contracts
        for req in &f.requires {
            let cond = fc.emit_expr(req);
            fc.emit_line(&format!(
                "if (!({})) {{ _mn_fail_runtime({}); }}",
                cond,
                c_raw_str_lit(&format!("contract failed: requires in {}", f.name))
            ));
        }

        fc.emit_fn_body(&f.body);
        let body_code = fc.finish();
        self.out.push_str(&body_code);
        let _ = writeln!(self.out, "}}\n");
    }

    fn emit_test_fns(&mut self) {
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
            let _ = writeln!(self.out, "static bool mn_test_{}(MnCtx* _ctx) {{", idx);
            let sig = FnSig {
                name: format!("__test_{}", idx),
                params: Vec::new(),
                ret: Type::Unit,
                err: None,
                uses: BTreeSet::new(),
            };
            let mut fc = FnEmitter::new(self, sig, true, Vec::new());
            fc.emit_line("(void)_ctx;");
            fc.emit_block_stmts(&t.body);
            fc.emit_line("return !_mn_current_test_failed;");
            let body_code = fc.finish();
            self.out.push_str(&body_code);
            let _ = writeln!(self.out, "}}\n");
        }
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
        if (mn_test_{idx}(&_tctx)) {{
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
                        Some(self.fn_sig_for_decl(f))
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
                let _ = writeln!(self.out, "        return 1;");
                let _ = writeln!(self.out, "    }}");
            } else {
                let _ = writeln!(self.out, "    (void){};", call);
            }
        }
        let _ = writeln!(self.out, "    return 0;");
        let _ = writeln!(self.out, "}}");
    }
}

struct ScopeFrame {
    locals: HashMap<String, (String, Type)>,
}

struct WithRestore {
    saved_var: String,
    loop_depth: usize,
}

struct FnEmitter<'a, 'b> {
    cg: &'a mut Codegen<'b>,
    sig: FnSig,
    has_ctx: bool,
    fn_ensures: Vec<Expr>,
    buf: String,
    indent: usize,
    tmp_counter: usize,
    var_counter: usize,
    scopes: Vec<ScopeFrame>,
    declared_c_vars: HashSet<String>,
    loop_depth: usize,
    with_stack: Vec<WithRestore>,
}

impl<'a, 'b> FnEmitter<'a, 'b> {
    fn new(cg: &'a mut Codegen<'b>, sig: FnSig, has_ctx: bool, fn_ensures: Vec<Expr>) -> Self {
        Self {
            cg,
            sig,
            has_ctx,
            fn_ensures,
            buf: String::new(),
            indent: 1,
            tmp_counter: 0,
            var_counter: 0,
            scopes: vec![ScopeFrame {
                locals: HashMap::new(),
            }],
            declared_c_vars: HashSet::new(),
            loop_depth: 0,
            with_stack: Vec::new(),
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

    fn register_local(&mut self, monster_name: &str, c_name: String, ty: Type) {
        self.declared_c_vars.insert(c_name.clone());
        if let Some(top) = self.scopes.last_mut() {
            top.locals.insert(monster_name.to_string(), (c_name, ty));
        }
    }

    fn lookup_local(&self, monster_name: &str) -> Option<(String, Type)> {
        for frame in self.scopes.iter().rev() {
            if let Some(entry) = frame.locals.get(monster_name) {
                return Some(entry.clone());
            }
        }
        None
    }

    fn push_scope(&mut self) {
        self.scopes.push(ScopeFrame {
            locals: HashMap::new(),
        });
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn emit_line(&mut self, line: &str) {
        for _ in 0..self.indent {
            self.buf.push_str("    ");
        }
        self.buf.push_str(line);
        self.buf.push('\n');
    }

    fn node_type(&self, span: Span) -> Option<Type> {
        self.cg
            .checked
            .node_types
            .get(&(span.start, span.end))
            .cloned()
    }

    fn node_error(&self, span: Span) -> Option<Type> {
        self.cg
            .checked
            .node_errors
            .get(&(span.start, span.end))
            .cloned()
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
            ExprKind::StructLit { name, .. } => Type::Struct(name.clone()),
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
            ExprKind::Call { callee, .. } => {
                if let ExprKind::Ident(name) = &callee.kind {
                    if let Some(sig) = self.cg.checked.functions.get(name) {
                        return self.cg.canonical_type(&sig.ret);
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
                            ("Int", "to_str") | ("Float", "to_str") | ("Bool", "to_str") => {
                                return Type::Str
                            }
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
                    if let Some(raw) = self.node_type(base.span) {
                        if matches!(raw, Type::Distinct(_)) {
                            return self.cg.canonical_type(&raw);
                        }
                    }
                }
                if let Type::Struct(sname) = bty {
                    if let Some(sinfo) = self.cg.checked.structs.get(&sname) {
                        if let Some((_, fty)) = sinfo.fields.iter().find(|(fn_, _)| fn_ == name) {
                            return self.cg.canonical_type(fty);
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
            ExprKind::With { body, .. } | ExprKind::Block(body) => {
                if let Some(Stmt::Expr(e)) = body.stmts.last() {
                    self.expr_type(e)
                } else {
                    Type::Unit
                }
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
                _ => Type::Unknown,
            },
        }
    }

    fn emit_restore_with_all(&mut self) {
        for i in (0..self.with_stack.len()).rev() {
            let sv = self.with_stack[i].saved_var.clone();
            self.emit_line(&format!("*_ctx = {};", sv));
        }
    }

    fn emit_restore_with_in_loop(&mut self) {
        let cur_loop = self.loop_depth;
        for i in (0..self.with_stack.len()).rev() {
            if self.with_stack[i].loop_depth >= cur_loop {
                let sv = self.with_stack[i].saved_var.clone();
                self.emit_line(&format!("*_ctx = {};", sv));
            }
        }
    }

    fn emit_ensures_and_return(&mut self, val_expr: &str) {
        let ret_ty = self.cg.canonical_type(&self.sig.ret);
        let ret_c = self.cg.c_type(&ret_ty);
        let ensures = self.fn_ensures.clone();

        let ret_val_var = if !ensures.is_empty() || !self.with_stack.is_empty() {
            let rvar = self.fresh_tmp();
            self.emit_line(&format!("{} {} = {};", ret_c, rvar, val_expr));
            if !ensures.is_empty() {
                self.push_scope();
                self.register_local("result", rvar.clone(), ret_ty.clone());
                for ens in &ensures {
                    let cond = self.emit_expr(ens);
                    self.emit_line(&format!(
                        "if (!({})) {{ _mn_fail_runtime({}); }}",
                        cond,
                        c_raw_str_lit(&format!("contract failed: ensures in {}", self.sig.name))
                    ));
                }
                self.pop_scope();
            }
            rvar
        } else {
            val_expr.to_string()
        };

        self.emit_restore_with_all();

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
            self.emit_ensures_and_return(self.cg.zero_init(&ret_ty));
            return;
        }
        for stmt in &body.stmts[..len - 1] {
            self.emit_stmt(stmt);
        }
        let last = &body.stmts[len - 1];
        match last {
            Stmt::Expr(e) => {
                if ret_ty != Type::Unit && ret_ty != Type::Unknown {
                    let v = self.emit_expr(e);
                    let cloned = self.cg.clone_expr(&ret_ty, &v);
                    self.emit_ensures_and_return(&cloned);
                } else {
                    let v = self.emit_expr(e);
                    self.emit_line(&format!("(void)({});", v));
                    self.emit_ensures_and_return("0");
                }
            }
            Stmt::Return { .. } | Stmt::Fail { .. } => {
                self.emit_stmt(last);
            }
            _ => {
                self.emit_stmt(last);
                self.emit_ensures_and_return(self.cg.zero_init(&ret_ty));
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
                let v = self.emit_expr(e);
                let canon_expected = self.cg.canonical_type(expected_ty);
                let actual = self.cg.canonical_type(&self.expr_type(e));
                if canon_expected != Type::Unit
                    && canon_expected != Type::Unknown
                    && actual == canon_expected
                {
                    let cloned = self.cg.clone_expr(&canon_expected, &v);
                    self.emit_line(&format!("{} = {};", tvar, cloned));
                } else {
                    self.emit_line(&format!("(void)({});", v));
                }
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
                let resolved_ty = self
                    .node_type(*span)
                    .or_else(|| self.node_type(value.span))
                    .or_else(|| ty.as_ref().map(|t| self.cg.resolve_type_expr(t)))
                    .unwrap_or_else(|| self.expr_type(value));
                let canon = self.cg.canonical_type(&resolved_ty);
                let val_c = self.emit_expr(value);
                if name == "_" {
                    self.emit_line(&format!("(void)({});", val_c));
                } else {
                    let c_name = self.alloc_local_c_name(name);
                    let c_ty = self.cg.c_type(&canon);
                    let cloned = self.cg.clone_expr(&canon, &val_c);
                    self.emit_line(&format!("{} {} = {};", c_ty, c_name, cloned));
                    self.register_local(name, c_name, canon);
                }
            }
            Stmt::Assign { target, value, .. } => {
                let target_ty = self.expr_type(target);
                let val_c = self.emit_expr(value);
                let cloned = self.cg.clone_expr(&target_ty, &val_c);
                let lhs = self.emit_lvalue(target);
                self.emit_line(&format!("{} = {};", lhs, cloned));
            }
            Stmt::Return { value, .. } => {
                let ret_ty = self.cg.canonical_type(&self.sig.ret);
                if let Some(expr) = value {
                    let v = self.emit_expr(expr);
                    let cloned = self.cg.clone_expr(&ret_ty, &v);
                    self.emit_ensures_and_return(&cloned);
                } else {
                    self.emit_ensures_and_return(self.cg.zero_init(&ret_ty));
                }
            }
            Stmt::Fail { value, .. } => {
                let err_val = self.emit_expr(value);
                let ret_ty = self.cg.canonical_type(&self.sig.ret);
                let err_ty = self
                    .sig
                    .err
                    .clone()
                    .unwrap_or_else(|| self.expr_type(value));
                let try_c = self.cg.c_try_type(&ret_ty, &err_ty);
                let res_tmp = self.fresh_tmp();
                self.emit_line(&format!("{} {} = {{0}};", try_c, res_tmp));
                self.emit_line(&format!("{}.is_err = true;", res_tmp));
                self.emit_line(&format!("{}.val.err = {};", res_tmp, err_val));
                self.emit_restore_with_all();
                self.emit_line(&format!("return {};", res_tmp));
            }
            Stmt::Break(_) => {
                self.emit_restore_with_in_loop();
                self.emit_line("break;");
            }
            Stmt::Continue(_) => {
                self.emit_restore_with_in_loop();
                self.emit_line("continue;");
            }
            Stmt::While { cond, body, .. } => {
                self.emit_line("while (1) {");
                self.indent += 1;
                self.loop_depth += 1;
                let cond_c = self.emit_expr(cond);
                self.emit_line(&format!("if (!({})) {{ break; }}", cond_c));
                self.push_scope();
                self.emit_block_stmts(body);
                self.pop_scope();
                self.loop_depth -= 1;
                self.indent -= 1;
                self.emit_line("}");
            }
            Stmt::Loop { body, .. } => {
                self.emit_line("for (;;) {");
                self.indent += 1;
                self.loop_depth += 1;
                self.push_scope();
                self.emit_block_stmts(body);
                self.pop_scope();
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
                    let s_c = self.emit_expr(start);
                    let e_c = self.emit_expr(end);
                    let s_tmp = self.fresh_tmp();
                    let e_tmp = self.fresh_tmp();
                    self.emit_line(&format!("int64_t {} = {};", s_tmp, s_c));
                    self.emit_line(&format!("int64_t {} = {};", e_tmp, e_c));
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
                    self.push_scope();
                    if var != "_" {
                        self.register_local(var, loop_var, Type::Int);
                    }
                    self.emit_block_stmts(body);
                    self.pop_scope();
                    self.loop_depth -= 1;
                    self.indent -= 1;
                    self.emit_line("}");
                }
                ForIter::Expr(list_expr) => {
                    let list_ty = self.expr_type(list_expr);
                    let elem_ty = match &list_ty {
                        Type::List(inner) => (**inner).clone(),
                        _ => Type::Unknown,
                    };
                    let list_c_ty = self.cg.c_type(&list_ty);
                    let list_val = self.emit_expr(list_expr);
                    let list_tmp = self.fresh_tmp();
                    self.emit_line(&format!("{} {} = {};", list_c_ty, list_tmp, list_val));
                    let idx_tmp = self.fresh_tmp();
                    self.emit_line(&format!(
                        "for (int64_t {0} = 0; {0} < {1}.len; {0}++) {{",
                        idx_tmp, list_tmp
                    ));
                    self.indent += 1;
                    self.loop_depth += 1;
                    self.push_scope();
                    if var != "_" {
                        let elem_c_ty = self.cg.c_type(&elem_ty);
                        let elem_var = self.alloc_local_c_name(var);
                        let elem_access = format!("{}.data[{}]", list_tmp, idx_tmp);
                        let cloned = self.cg.clone_expr(&elem_ty, &elem_access);
                        self.emit_line(&format!("{} {} = {};", elem_c_ty, elem_var, cloned));
                        self.register_local(var, elem_var, elem_ty);
                    }
                    self.emit_block_stmts(body);
                    self.pop_scope();
                    self.loop_depth -= 1;
                    self.indent -= 1;
                    self.emit_line("}");
                }
            },
            Stmt::Expr(expr) => {
                let v = self.emit_expr(expr);
                self.emit_line(&format!("(void)({});", v));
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
                    if let Some(raw) = self.node_type(base.span) {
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
            ExprKind::Int(n) => c_int_lit(*n),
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
                // Check if bare enum/error zero-arg variant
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
                for el in elems {
                    let el_c = self.emit_expr(el);
                    self.emit_line(&format!("mn_list_{}_push(&{}, {});", elem_id, tmp, el_c));
                }
                tmp
            }
            ExprKind::StructLit { name, fields } => {
                let sname = sanitize_ident(name);
                let mut evaled = Vec::with_capacity(fields.len());
                for (fname, fexpr) in fields {
                    let fty = self
                        .cg
                        .checked
                        .structs
                        .get(name)
                        .and_then(|s| s.fields.iter().find(|(n, _)| n == fname))
                        .map(|(_, t)| t.clone())
                        .unwrap_or_else(|| self.expr_type(fexpr));
                    let v = self.emit_expr(fexpr);
                    let cloned = self.cg.clone_expr(&fty, &v);
                    evaled.push((fname.clone(), cloned));
                }
                let tmp = self.fresh_tmp();
                self.emit_line(&format!("MnS_{} {} = {{0}};", sname, tmp));
                for (fname, val) in evaled {
                    self.emit_line(&format!(
                        "{}.mn_f_{} = {};",
                        tmp,
                        sanitize_ident(&fname),
                        val
                    ));
                }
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
                            let tmp = self.fresh_tmp();
                            self.emit_line(&format!(
                                "MnE_{} {} = {{0}};",
                                sanitize_ident(obj),
                                tmp
                            ));
                            self.emit_line(&format!(
                                "{}.tag = MnTag_{}_{};",
                                tmp,
                                sanitize_ident(obj),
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
                    if let Some(raw) = self.node_type(base.span) {
                        if matches!(raw, Type::Distinct(_)) {
                            return base_c;
                        }
                    }
                }
                format!("({}).mn_f_{}", base_c, sanitize_ident(name))
            }
            ExprKind::Index { base, index } => {
                let bty = self.expr_type(base);
                let elem_ty = match bty {
                    Type::List(inner) => *inner,
                    _ => Type::Int,
                };
                let elem_id = self.cg.c_type_id(&elem_ty);
                let b_c = self.emit_expr(base);
                let i_c = self.emit_expr(index);
                format!("mn_list_{}_get({}, {})", elem_id, b_c, i_c)
            }
            ExprKind::Call { callee, args } => self.emit_call(expr, callee, args),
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
                let cloned_ok = self.cg.clone_expr(&res_ty, &format!("{}.val", opt_tmp));
                self.emit_line(&format!("{} = {};", res_tmp, cloned_ok));
                self.indent -= 1;
                self.emit_line("} else {");
                self.indent += 1;
                let fb_c = self.emit_expr(fallback);
                let cloned_fb = self.cg.clone_expr(&res_ty, &fb_c);
                self.emit_line(&format!("{} = {};", res_tmp, cloned_fb));
                self.indent -= 1;
                self.emit_line("}");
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
                self.push_scope();
                let has_else = else_block.is_some();
                if has_else && res_ty != Type::Unit && res_ty != Type::Unknown {
                    self.emit_block_value(then_block, Some(&res_tmp), &res_ty);
                } else {
                    self.emit_block_stmts(then_block);
                }
                self.pop_scope();
                self.indent -= 1;
                if let Some(eb) = else_block {
                    self.emit_line("} else {");
                    self.indent += 1;
                    self.push_scope();
                    if res_ty != Type::Unit && res_ty != Type::Unknown {
                        self.emit_block_value(eb, Some(&res_tmp), &res_ty);
                    } else {
                        self.emit_block_stmts(eb);
                    }
                    self.pop_scope();
                    self.indent -= 1;
                }
                self.emit_line("}");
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
                    self.compile_pattern(&arm.pattern, &scrut_tmp, &scrut_ty, &mut conds, &mut bindings);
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
                    self.push_scope();
                    for (bname, bexpr, bty) in bindings {
                        let cname = self.alloc_local_c_name(&bname);
                        let cty = self.cg.c_type(&bty);
                        let cloned = self.cg.clone_expr(&bty, &bexpr);
                        self.emit_line(&format!("{} {} = {};", cty, cname, cloned));
                        self.register_local(&bname, cname, bty);
                    }
                    let body_val = self.emit_expr(&arm.body);
                    let arm_ty = self.cg.canonical_type(&self.expr_type(&arm.body));
                    let canon_res = self.cg.canonical_type(&res_ty);
                    if canon_res != Type::Unit && canon_res != Type::Unknown && arm_ty == canon_res {
                        let cloned = self.cg.clone_expr(&res_ty, &body_val);
                        self.emit_line(&format!("{} = {};", res_tmp, cloned));
                    } else {
                        self.emit_line(&format!("(void)({});", body_val));
                    }
                    self.pop_scope();
                    self.indent -= 1;
                }
                if !arms.is_empty() {
                    self.emit_line("}");
                }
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
                } else {
                    self.emit_line(&format!("MnCtx {} = *_ctx;", saved_var));
                    self.with_stack.push(WithRestore {
                        saved_var: saved_var.clone(),
                        loop_depth: self.loop_depth,
                    });
                }

                for ov in overrides {
                    self.emit_cap_override(ov);
                }

                self.push_scope();
                if res_ty != Type::Unit && res_ty != Type::Unknown {
                    self.emit_block_value(body, Some(&res_tmp), &res_ty);
                } else {
                    self.emit_block_stmts(body);
                }
                self.pop_scope();

                if created_local_ctx {
                    self.has_ctx = false;
                } else {
                    self.emit_line(&format!("*_ctx = {};", saved_var));
                    self.with_stack.pop();
                }

                self.indent -= 1;
                self.emit_line("}");
                res_tmp
            }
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
                self.push_scope();
                if res_ty != Type::Unit && res_ty != Type::Unknown {
                    self.emit_block_value(block, Some(&res_tmp), &res_ty);
                } else {
                    self.emit_block_stmts(block);
                }
                self.pop_scope();
                self.indent -= 1;
                self.emit_line("}");
                res_tmp
            }
        }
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
                self.emit_line("if (_ctx->rand_state == 0) { _ctx->rand_state = 0x9e3779b97f4a7c15ULL; }");
            }
            ("Env", "mock") if ov.args.len() >= 2 => {
                let k = self.emit_expr(&ov.args[0]);
                let v = self.emit_expr(&ov.args[1]);
                self.emit_line(&format!("_mn_ctx_set_env(_ctx, {}, {});", k, v));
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
                if let Type::Enum(ename) = &canon {
                    if self
                        .cg
                        .checked
                        .enums
                        .get(ename)
                        .is_some_and(|e| e.variants.iter().any(|v| v.name == *name && v.fields.is_empty()))
                    {
                        conds.push(format!(
                            "(({}).tag == MnTag_{}_{})",
                            val_expr,
                            sanitize_ident(ename),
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
                        .is_some_and(|e| e.variants.iter().any(|v| v.name == *name && v.fields.is_empty()))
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
                Type::Enum(ename) => {
                    let target_name = enum_name.as_deref().unwrap_or(ename.as_str());
                    let s_ename = sanitize_ident(target_name);
                    let s_vname = sanitize_ident(variant_name);
                    conds.push(format!("(({}).tag == MnTag_{}_{})", val_expr, s_ename, s_vname));
                    if let Some(info) = self.cg.checked.enums.get(target_name).cloned() {
                        if let Some(vinfo) = info.variants.iter().find(|v| v.name == *variant_name) {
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
                                    self.compile_pattern(subpat, &field_access, fty, conds, bindings);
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
            Type::Int | Type::Float | Type::Bool | Type::Unit | Type::Unknown => {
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
                let inner_eq = self.emit_eq_expr(inner, &format!("{}.val", ta), &format!("{}.val", tb));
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
            Type::Struct(sname) => {
                if let Some(info) = self.cg.checked.structs.get(sname).cloned() {
                    let ta = self.fresh_tmp();
                    let tb = self.fresh_tmp();
                    let ct = self.cg.c_type(&canon);
                    self.emit_line(&format!("{} {} = {};", ct, ta, a));
                    self.emit_line(&format!("{} {} = {};", ct, tb, b));
                    if info.fields.is_empty() {
                        self.emit_line(&format!("(void){}; (void){};", ta, tb));
                    }
                    let res = self.fresh_tmp();
                    self.emit_line(&format!("bool {} = true;", res));
                    for (fname, fty) in &info.fields {
                        let sf = sanitize_ident(fname);
                        let feq = self.emit_eq_expr(
                            fty,
                            &format!("{}.mn_f_{}", ta, sf),
                            &format!("{}.mn_f_{}", tb, sf),
                        );
                        self.emit_line(&format!("if (!({})) {{ {} = false; }}", feq, res));
                    }
                    res
                } else {
                    "false".to_string()
                }
            }
            Type::Enum(ename) => {
                let info = self.cg.checked.enums.get(ename).cloned();
                self.emit_enum_eq(ename, &canon, info.as_ref(), false, a, b)
            }
            Type::Error(ename) => {
                let info = self.cg.checked.errors.get(ename).cloned();
                self.emit_enum_eq(ename, &canon, info.as_ref(), true, a, b)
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
                let ok_eq = self.emit_eq_expr(ok_ty, &format!("{}.val.ok", ta), &format!("{}.val.ok", tb));
                self.emit_line(&format!("{} = {};", res, ok_eq));
                self.indent -= 1;
                self.emit_line("} else {");
                self.indent += 1;
                let err_eq = self.emit_eq_expr(err_ty, &format!("{}.val.err", ta), &format!("{}.val.err", tb));
                self.emit_line(&format!("{} = {};", res, err_eq));
                self.indent -= 1;
                self.emit_line("}");
                self.indent -= 1;
                self.emit_line("}");
                res
            }
            Type::Distinct(_) => unreachable!(),
        }
    }

    fn emit_enum_eq(
        &mut self,
        ename: &str,
        canon: &Type,
        info: Option<&EnumInfo>,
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
        if let Some(info) = info {
            let has_fields = info.variants.iter().any(|v| !v.fields.is_empty());
            if has_fields {
                let sname = sanitize_ident(ename);
                let tag_prefix = if is_error { "MnErrTag" } else { "MnTag" };
                self.emit_line(&format!("if ({}) {{", res));
                self.indent += 1;
                self.emit_line(&format!("switch ({}.tag) {{", ta));
                for v in &info.variants {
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
                let rc = self.emit_expr(right);
                self.emit_line(&format!("{} = {};", res, rc));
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
                let rc = self.emit_expr(right);
                self.emit_line(&format!("{} = {};", res, rc));
                self.indent -= 1;
                self.emit_line("}");
                res
            }
            BinOp::Add => {
                let lty = self.expr_type(left);
                let lc = self.emit_expr(left);
                let rc = self.emit_expr(right);
                if lty == Type::Str {
                    format!("mn_str_concat({}, {})", lc, rc)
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

    /// Evaluates an expression that may return either `MnTry_<T>_<E>` (from a fallible fn call)
    /// or `MnRes_<T>_<E>` (from `Result[T, E]`).
    fn emit_fallible_value(&mut self, inner: &Expr) -> (String, Type, Type, bool) {
        if let ExprKind::Call { callee, args } = &inner.kind {
            if let ExprKind::Ident(fname) = &callee.kind {
                if let Some(sig) = self.cg.checked.functions.get(fname).cloned() {
                    if let Some(err_ty) = sig.err.clone() {
                        let ret_ty = self.cg.canonical_type(&sig.ret);
                        let err_canon = self.cg.canonical_type(&err_ty);
                        let raw_call = self.emit_user_call(&sig, args);
                        return (raw_call, ret_ty, err_canon, true);
                    }
                }
            }
        }
        let ty = self.expr_type(inner);
        let val = self.emit_expr(inner);
        match ty {
            Type::Result(ok, err) => (val, *ok, *err, false),
            other => {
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
        self.emit_restore_with_all();
        let fn_ret = self.cg.canonical_type(&self.sig.ret);
        let fn_err = self.sig.err.clone().unwrap_or_else(|| err_ty.clone());
        let fn_try_c = self.cg.c_try_type(&fn_ret, &fn_err);
        let ret_tmp = self.fresh_tmp();
        self.emit_line(&format!("{} {} = {{0}};", fn_try_c, ret_tmp));
        self.emit_line(&format!("{}.is_err = true;", ret_tmp));
        self.emit_line(&format!("{}.val.err = {}.val.err;", ret_tmp, box_tmp));
        self.emit_line(&format!("return {};", ret_tmp));
        self.indent -= 1;
        self.emit_line("}");

        let _ = outer;
        format!("{}.val.ok", box_tmp)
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
        let cloned_ok = self.cg.clone_expr(&res_ty, &format!("{}.val.ok", box_tmp));
        self.emit_line(&format!("{} = {};", res_tmp, cloned_ok));
        self.indent -= 1;
        self.emit_line("} else {");
        self.indent += 1;
        self.push_scope();
        if err_var != "_" {
            let err_c_ty = self.cg.c_type(&err_ty);
            let err_cname = self.alloc_local_c_name(err_var);
            let cloned_err = self.cg.clone_expr(&err_ty, &format!("{}.val.err", box_tmp));
            self.emit_line(&format!("{} {} = {};", err_c_ty, err_cname, cloned_err));
            self.register_local(err_var, err_cname, err_ty);
        }
        if res_ty != Type::Unit && res_ty != Type::Unknown {
            self.emit_block_value(handler, Some(&res_tmp), &res_ty);
        } else {
            self.emit_block_stmts(handler);
        }
        self.pop_scope();
        self.indent -= 1;
        self.emit_line("}");
        res_tmp
    }

    fn emit_user_call(&mut self, sig: &FnSig, args: &[Expr]) -> String {
        let mut call_args = Vec::new();
        if !sig.uses.is_empty() {
            call_args.push("_ctx".to_string());
        }
        for (idx, arg) in args.iter().enumerate() {
            let pty = sig
                .params
                .get(idx)
                .map(|(_, t)| t.clone())
                .unwrap_or_else(|| self.expr_type(arg));
            let val_c = self.emit_expr(arg);
            call_args.push(self.cg.clone_expr(&pty, &val_c));
        }
        format!("mn_fn_{}({})", sanitize_ident(&sig.name), call_args.join(", "))
    }

    fn emit_call(&mut self, call_expr: &Expr, callee: &Expr, args: &[Expr]) -> String {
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
                    let cloned = self.cg.clone_expr(&inner_ty, &val_c);
                    let tmp = self.fresh_tmp();
                    let opt_c = self.cg.c_type(&Type::Option(Box::new(inner_ty)));
                    self.emit_line(&format!("{} {} = {{0}};", opt_c, tmp));
                    self.emit_line(&format!("{}.is_some = true;", tmp));
                    self.emit_line(&format!("{}.val = {};", tmp, cloned));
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
                        let cloned = self.cg.clone_expr(&ok_ty, &val_c);
                        self.emit_line(&format!("{}.is_err = false;", tmp));
                        self.emit_line(&format!("{}.val.ok = {};", tmp, cloned));
                    } else {
                        let err_ty = match &res_ty {
                            Type::Result(_, err) => (**err).clone(),
                            _ => self.expr_type(&args[0]),
                        };
                        let cloned = self.cg.clone_expr(&err_ty, &val_c);
                        self.emit_line(&format!("{}.is_err = true;", tmp));
                        self.emit_line(&format!("{}.val.err = {};", tmp, cloned));
                    }
                    return tmp;
                }
                if let Some(sig) = self.cg.checked.functions.get(name).cloned() {
                    return self.emit_user_call(&sig, args);
                }
                // Bare variant constructor inferred from call_expr type
                let call_ty = self.expr_type(call_expr);
                if let Type::Enum(ename) = &call_ty {
                    return self.emit_variant_construct(ename, name, false, args);
                }
                if let Type::Error(ename) = &call_ty {
                    return self.emit_variant_construct(ename, name, true, args);
                }
                let mut evaled = Vec::new();
                for a in args {
                    evaled.push(self.emit_expr(a));
                }
                format!("mn_fn_{}({})", sanitize_ident(name), evaled.join(", "))
            }
            ExprKind::Field { base, name: method } => {
                if let ExprKind::Ident(obj) = &base.kind {
                    if self.lookup_local(obj).is_none() {
                        // Built-in capabilities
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
                                return format!("mn_env_get(_ctx, {})", k);
                            }
                            ("Env", "args") if args.is_empty() => {
                                return "mn_env_args(_ctx)".to_string();
                            }
                            ("Fs", "read_to_str") if args.len() == 1 => {
                                let p = self.emit_expr(&args[0]);
                                return format!("mn_fs_read_to_str(_ctx, {})", p);
                            }
                            ("Fs", "write_str") if args.len() == 2 => {
                                let p = self.emit_expr(&args[0]);
                                let c = self.emit_expr(&args[1]);
                                return format!("mn_fs_write_str(_ctx, {}, {})", p, c);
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
                            ("Int", "to_str") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("mn_int_to_str({})", a);
                            }
                            ("Int", "div") if args.len() == 2 => {
                                let a = self.emit_expr(&args[0]);
                                let b = self.emit_expr(&args[1]);
                                return format!("mn_int_div({}, {})", a, b);
                            }
                            ("Int", "parse") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("mn_int_parse({})", a);
                            }
                            ("Int", "abs") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                let tmp = self.fresh_tmp();
                                self.emit_line(&format!("int64_t {} = {};", tmp, a));
                                return format!("({} < 0 ? -{} : {})", tmp, tmp, tmp);
                            }
                            ("Float", "from_int") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("((double)({}))", a);
                            }
                            ("Float", "to_str") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("mn_float_to_str({})", a);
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
                                return format!("mn_str_concat({}, {})", a, b);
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
                                return format!("mn_str_trim({})", a);
                            }
                            ("Str", "lines") if args.len() == 1 => {
                                let a = self.emit_expr(&args[0]);
                                return format!("mn_str_lines({})", a);
                            }
                            ("Str", "split") if args.len() == 2 => {
                                let a = self.emit_expr(&args[0]);
                                let b = self.emit_expr(&args[1]);
                                return format!("mn_str_split({}, {})", a, b);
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
                                return format!("mn_str_replace({}, {}, {})", a, b, c);
                            }
                            ("List", "new") if args.is_empty() => {
                                let ty = self.expr_type(call_expr);
                                if let Type::List(inner) = ty {
                                    return format!("mn_list_{}_new()", self.cg.c_type_id(&inner));
                                }
                            }
                            ("Option", "Some") if args.len() == 1 => {
                                let opt_ty = self.expr_type(call_expr);
                                let inner_ty = match &opt_ty {
                                    Type::Option(inner) => (**inner).clone(),
                                    _ => self.expr_type(&args[0]),
                                };
                                let val_c = self.emit_expr(&args[0]);
                                let cloned = self.cg.clone_expr(&inner_ty, &val_c);
                                let tmp = self.fresh_tmp();
                                let opt_c = self.cg.c_type(&Type::Option(Box::new(inner_ty)));
                                self.emit_line(&format!("{} {} = {{0}};", opt_c, tmp));
                                self.emit_line(&format!("{}.is_some = true;", tmp));
                                self.emit_line(&format!("{}.val = {};", tmp, cloned));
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
                                    let cloned = self.cg.clone_expr(&ok_ty, &val_c);
                                    self.emit_line(&format!("{}.is_err = false;", tmp));
                                    self.emit_line(&format!("{}.val.ok = {};", tmp, cloned));
                                } else {
                                    let err_ty = match &res_ty {
                                        Type::Result(_, err) => (**err).clone(),
                                        _ => self.expr_type(&args[0]),
                                    };
                                    let cloned = self.cg.clone_expr(&err_ty, &val_c);
                                    self.emit_line(&format!("{}.is_err = true;", tmp));
                                    self.emit_line(&format!("{}.val.err = {};", tmp, cloned));
                                }
                                return tmp;
                            }
                            _ => {}
                        }
                        if self.cg.checked.type_aliases.contains_key(obj)
                            && method == "parse"
                            && args.len() == 1
                        {
                            let a = self.emit_expr(&args[0]);
                            return format!("mn_parse_{}({})", sanitize_ident(obj), a);
                        }
                        if self.cg.checked.enums.contains_key(obj) {
                            return self.emit_variant_construct(obj, method, false, args);
                        }
                        if self.cg.checked.errors.contains_key(obj) {
                            return self.emit_variant_construct(obj, method, true, args);
                        }
                    }
                }

                // Instance method calls
                let bty = self.expr_type(base);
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
                            return format!("mn_str_trim({})", s);
                        }
                        "concat" if args.len() == 1 => {
                            let s = self.emit_expr(base);
                            let other = self.emit_expr(&args[0]);
                            return format!("mn_str_concat({}, {})", s, other);
                        }
                        "lines" if args.is_empty() => {
                            let s = self.emit_expr(base);
                            return format!("mn_str_lines({})", s);
                        }
                        "split" if args.len() == 1 => {
                            let s = self.emit_expr(base);
                            let sep = self.emit_expr(&args[0]);
                            return format!("mn_str_split({}, {})", s, sep);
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
                            return format!("mn_str_replace({}, {}, {})", s, f, t);
                        }
                        _ => {}
                    },
                    Type::Int if method == "to_str" && args.is_empty() => {
                        let v = self.emit_expr(base);
                        return format!("mn_int_to_str({})", v);
                    }
                    Type::Float if method == "to_str" && args.is_empty() => {
                        let v = self.emit_expr(base);
                        return format!("mn_float_to_str({})", v);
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
                                    let tmp = self.fresh_tmp();
                                    let lct = self.cg.c_type(&bty);
                                    self.emit_line(&format!("{} {} = {};", lct, tmp, bval));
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
                                return format!("mn_list_{}_get({}, {})", inner_id, l, i);
                            }
                            "len" if args.is_empty() => {
                                let l = self.emit_expr(base);
                                return format!("mn_list_{}_len({})", inner_id, l);
                            }
                            _ => {}
                        }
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
                            let cloned_ok = self.cg.clone_expr(inner, &format!("{}.val", otmp));
                            self.emit_line(&format!("{} = {};", res, cloned_ok));
                            self.indent -= 1;
                            self.emit_line("} else {");
                            self.indent += 1;
                            let fb = self.emit_expr(&args[0]);
                            let cloned_fb = self.cg.clone_expr(inner, &fb);
                            self.emit_line(&format!("{} = {};", res, cloned_fb));
                            self.indent -= 1;
                            self.emit_line("}");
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

                // Fallback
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
        ename: &str,
        vname: &str,
        is_error: bool,
        args: &[Expr],
    ) -> String {
        let s_ename = sanitize_ident(ename);
        let s_vname = sanitize_ident(vname);
        let struct_prefix = if is_error { "MnErr" } else { "MnE" };
        let tag_prefix = if is_error { "MnErrTag" } else { "MnTag" };

        let fields = if is_error {
            self.cg
                .checked
                .errors
                .get(ename)
                .and_then(|e| e.variants.iter().find(|v| v.name == vname))
                .map(|v| v.fields.clone())
                .unwrap_or_default()
        } else {
            self.cg
                .checked
                .enums
                .get(ename)
                .and_then(|e| e.variants.iter().find(|v| v.name == vname))
                .map(|v| v.fields.clone())
                .unwrap_or_default()
        };

        let mut evaled = Vec::new();
        for (idx, arg) in args.iter().enumerate() {
            let (fname, fty) = fields
                .get(idx)
                .cloned()
                .unwrap_or_else(|| (format!("f{}", idx), self.expr_type(arg)));
            let val = self.emit_expr(arg);
            let cloned = self.cg.clone_expr(&fty, &val);
            evaled.push((fname, cloned));
        }

        let tmp = self.fresh_tmp();
        self.emit_line(&format!("{}_{} {} = {{0}};", struct_prefix, s_ename, tmp));
        self.emit_line(&format!(
            "{}.tag = {}_{}_{};",
            tmp, tag_prefix, s_ename, s_vname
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
        tmp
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
            functions: HashMap::new(),
            node_types: HashMap::new(),
            node_errors: HashMap::new(),
        }
    }

    fn compile_and_run_c(c_src: &str, tag: &str) -> (i32, String, String) {
        let dir = std::env::temp_dir();
        let pid = std::process::id();
        let c_path = dir.join(format!("monster_cg_{}_{}.c", tag, pid));
        let bin_path = dir.join(format!("monster_cg_{}_{}", tag, pid));
        std::fs::write(&c_path, c_src).expect("write temp c file");

        let compile = Command::new("gcc")
            .args([
                "-std=c11",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Wshadow",
                "-Werror",
            ])
            .arg(&c_path)
            .arg("-o")
            .arg(&bin_path)
            .output()
            .expect("invoke gcc");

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

    #[test]
    fn test_prelude_and_str_helpers_compile_strict() {
        let checked = empty_checked(Program { items: vec![] });
        let c = generate_c(&checked, false);
        assert!(c.contains("#define _POSIX_C_SOURCE 200809L"));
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
            name: "main".into(),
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
        // let mut a = [1, 2]
        // let mut b = a
        // b.push(3)
        // assert_eq(a.len(), 2)
        // assert_eq(b.len(), 3)
        // assert_eq(a[0] ?? 0, 1)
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
            name: "safe_inc".into(),
            params: vec![Param {
                name: "x".into(),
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
            name: "propagate".into(),
            params: vec![Param {
                name: "x".into(),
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
            name: "Node".into(),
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
                fields: vec![("val".into(), Type::Int), ("children".into(), list_node.clone())],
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
            name: "Status".into(),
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

        // fn helper() -> Int uses (Clock) {
        //   with Clock.fixed(500) {
        //     return Clock.now_ms()
        //   }
        // }
        let helper = FnDecl {
            name: "helper".into(),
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
                                            args: vec![
                                                Expr {
                                                    kind: ExprKind::Call {
                                                        callee: Box::new(Expr {
                                                            kind: ExprKind::Ident("helper".into()),
                                                            span: sp(39, 40),
                                                        }),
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
            name: "Boom".into(),
            variants: vec![Variant {
                name: "Kaboom".into(),
                fields: vec![],
                span: sp(1, 2),
            }],
            span: sp(3, 4),
        };
        let main_fn = FnDecl {
            name: "main".into(),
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
}
