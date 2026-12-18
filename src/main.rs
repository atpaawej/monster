use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command};

use monster::ast::{BinOp, Item, Program, RefineTarget, Refinement, TypeParam};
use monster::checker;
use monster::codegen;
use monster::diag::DiagnosticBag;
use monster::doctor;
use monster::fmt;
use monster::lsp;
use monster::module;
use monster::pkg;
use monster::types::CheckedProgram;

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || args[0] == "-h" || args[0] == "--help" {
        print_help();
        return;
    }

    let exit_code = match args[0].as_str() {
        "check" => cmd_check(&args[1..]),
        "build" => cmd_build(&args[1..]),
        "run" => cmd_run(&args[1..]),
        "test" => cmd_test(&args[1..]),
        "fmt" => cmd_fmt(&args[1..]),
        "ctx" => cmd_ctx(&args[1..]),
        "lsp" => cmd_lsp(&args[1..]),
        "new" => cmd_new_cli(&args[1..]),
        "init" => cmd_init_cli(&args[1..]),
        "add" => cmd_add_cli(&args[1..]),
        "install" => cmd_install_cli(&args[1..]),
        "doctor" => cmd_doctor_cli(&args[1..]),
        "upgrade" => cmd_upgrade_cli(&args[1..]),
        "uninstall" => cmd_uninstall_cli(&args[1..]),
        other => {
            eprintln!("unknown command `{}`\n", other);
            print_help();
            2
        }
    };
    process::exit(exit_code);
}

fn print_help() {
    println!(
        "monster v0.3.0 — AI-agent-native compiled language

USAGE:
  monster new   <name>                  Scaffold a new Monster project
  monster init                          Initialize Monster project in current directory
  monster add   <path|github-url>       Add a dependency to monster.toml & monster.lock
  monster install                       Install dependencies from monster.toml
  monster check [file.mon] [--json]     Type, refinement, trait, and effect check
  monster build [file.mon] [-o <bin>]   Compile to native binary via C11 (-O3)
  monster run   [file.mon] [-- args...] Compile and run main()
  monster test  [file.mon]              Compile and run all inline test blocks
  monster fmt   <file.mon> [--check]    Format to canonical Monster style
  monster ctx   [file.mon]              Print compact API & contract summary for AI agents
  monster lsp                           Start Language Server Protocol (stdio JSON-RPC)
  monster doctor                        Verify C compiler, pthreads, SQLite, OpenSSL, PATH
  monster upgrade                       Upgrade Monster from GitHub Releases
  monster uninstall                     Remove ~/.monster installation"
    );
}

fn cmd_new_cli(args: &[String]) -> i32 {
    if args.len() != 1 {
        eprintln!("usage: monster new <name>");
        return 2;
    }
    pkg::cmd_new(&args[0])
}

fn cmd_init_cli(args: &[String]) -> i32 {
    if !args.is_empty() {
        eprintln!("usage: monster init");
        return 2;
    }
    pkg::cmd_init()
}

fn cmd_add_cli(args: &[String]) -> i32 {
    if args.len() != 1 {
        eprintln!("usage: monster add <path|github-url>");
        return 2;
    }
    pkg::cmd_add(&args[0])
}

fn cmd_install_cli(args: &[String]) -> i32 {
    if !args.is_empty() {
        eprintln!("usage: monster install");
        return 2;
    }
    pkg::cmd_install()
}

fn cmd_doctor_cli(args: &[String]) -> i32 {
    if !args.is_empty() {
        eprintln!("usage: monster doctor");
        return 2;
    }
    doctor::cmd_doctor()
}

fn cmd_upgrade_cli(args: &[String]) -> i32 {
    if !args.is_empty() {
        eprintln!("usage: monster upgrade");
        return 2;
    }
    doctor::cmd_upgrade()
}

fn cmd_uninstall_cli(args: &[String]) -> i32 {
    if !args.is_empty() {
        eprintln!("usage: monster uninstall");
        return 2;
    }
    doctor::cmd_uninstall()
}

fn resolve_entry_arg(maybe_file: Option<&str>) -> Result<String, i32> {
    if let Some(f) = maybe_file {
        return Ok(f.to_string());
    }
    match module::load_manifest(Path::new(".")) {
        Ok(m) => Ok(m.entry),
        Err(e) => {
            eprintln!("error: no file provided and failed to load monster.toml: {}", e);
            Err(2)
        }
    }
}

fn read_source(file: &str) -> Result<String, i32> {
    fs::read_to_string(file).map_err(|e| {
        eprintln!("error: could not read `{}`: {}", file, e);
        1
    })
}

fn analyze_file(file: &str) -> (Program, Option<CheckedProgram>, DiagnosticBag) {
    let (program, mut diags) = module::load_program(Path::new(file));
    if diags.has_errors() {
        return (program, None, diags);
    }
    let (checked, check_diags) = checker::check(&program);
    diags.extend(check_diags);
    (program, Some(checked), diags)
}

fn cmd_lsp(args: &[String]) -> i32 {
    if !args.is_empty() {
        eprintln!("usage: monster lsp");
        return 2;
    }
    match lsp::run_stdio() {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("lsp error: {}", e);
            1
        }
    }
}

fn cmd_check(args: &[String]) -> i32 {
    let mut file: Option<&str> = None;
    let mut json = false;
    for arg in args {
        if arg == "--json" {
            json = true;
        } else if file.is_none() {
            file = Some(arg);
        } else {
            eprintln!("unexpected argument `{}`", arg);
            return 2;
        }
    }
    let Ok(entry) = resolve_entry_arg(file) else {
        return 2;
    };
    let src = fs::read_to_string(&entry).unwrap_or_default();

    let (_prog, _checked, diags) = analyze_file(&entry);
    if json {
        print!("{}", diags.to_json(&entry));
    } else if diags.has_errors() {
        eprint!("{}", diags.to_human(&entry, &src));
    } else {
        println!("ok: {}", entry);
    }

    if diags.has_errors() { 1 } else { 0 }
}

fn compile_to_native(file: &str, out_bin: &Path, test_mode: bool) -> Result<(), i32> {
    let src = fs::read_to_string(file).unwrap_or_default();
    let (_prog, checked, diags) = analyze_file(file);
    if diags.has_errors() {
        eprint!("{}", diags.to_human(file, &src));
        return Err(1);
    }
    let Some(checked) = checked else {
        return Err(1);
    };

    let Some(cc) = doctor::detect_cc() else {
        eprintln!("error: no C compiler found (`cc`, `gcc`, or `clang`); run `monster doctor`");
        return Err(1);
    };

    let c_code = codegen::generate_c(&checked, test_mode);
    let stamp = format!(
        "monster_{}_{}.c",
        process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    );
    let c_path = env::temp_dir().join(stamp);
    if let Err(e) = fs::write(&c_path, c_code) {
        eprintln!("error: failed to write intermediate C file: {}", e);
        return Err(1);
    }

    let mut cmd = Command::new(cc);
    cmd.arg("-std=c11")
        .arg("-O3")
        .arg("-pthread")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Wno-unused-parameter")
        .arg("-Wno-unused-function")
        .arg("-Wno-unused-variable")
        .arg("-o")
        .arg(out_bin)
        .arg(&c_path);

    if checked.needs_sqlite {
        cmd.arg("-lsqlite3");
    }
    if checked.needs_tls {
        cmd.arg("-lssl").arg("-lcrypto");
    }
    if checked.needs_zlib {
        cmd.arg("-lz");
    }
    for lib in pkg::collect_build_libs(Path::new(file)) {
        cmd.arg(format!("-l{}", lib));
    }
    cmd.arg("-lm");

    let status = cmd.status();
    let _ = fs::remove_file(&c_path);

    match status {
        Ok(s) if s.success() => Ok(()),
        Ok(s) => {
            eprintln!("error: {} exited with status {:?}", cc, s.code());
            Err(1)
        }
        Err(e) => {
            eprintln!("error: failed to invoke {}: {}", cc, e);
            Err(1)
        }
    }
}

fn cmd_build(args: &[String]) -> i32 {
    let mut file: Option<&str> = None;
    let mut out: Option<&str> = None;
    let mut i = 0;
    while i < args.len() {
        if args[i] == "-o" {
            i += 1;
            if i >= args.len() {
                eprintln!("error: `-o` requires an output path");
                return 2;
            }
            out = Some(&args[i]);
        } else if file.is_none() {
            file = Some(&args[i]);
        } else {
            eprintln!("unexpected argument `{}`", args[i]);
            return 2;
        }
        i += 1;
    }
    let Ok(entry) = resolve_entry_arg(file) else {
        return 2;
    };

    let default_out = Path::new(&entry)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("a.out")
        .to_string();
    let out_path = PathBuf::from(out.unwrap_or(&default_out));

    match compile_to_native(&entry, &out_path, false) {
        Ok(()) => {
            println!("built: {}", out_path.display());
            0
        }
        Err(code) => code,
    }
}

fn run_temp_binary(file: &str, test_mode: bool, extra_args: &[String]) -> i32 {
    let bin_name = format!(
        "monster_bin_{}_{}",
        process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    );
    let bin_path = env::temp_dir().join(bin_name);
    if let Err(code) = compile_to_native(file, &bin_path, test_mode) {
        return code;
    }

    let status = Command::new(&bin_path).args(extra_args).status();
    let _ = fs::remove_file(&bin_path);
    match status {
        Ok(s) => s.code().unwrap_or(1),
        Err(e) => {
            eprintln!("error: failed to run compiled binary: {}", e);
            1
        }
    }
}

fn cmd_run(args: &[String]) -> i32 {
    if args.is_empty() {
        let Ok(entry) = resolve_entry_arg(None) else {
            eprintln!("usage: monster run [file.mon] [-- args...]");
            return 2;
        };
        return run_temp_binary(&entry, false, &[]);
    }
    if args[0] == "--" {
        let Ok(entry) = resolve_entry_arg(None) else {
            return 2;
        };
        return run_temp_binary(&entry, false, &args[1..]);
    }
    let extra = if args.len() > 1 && args[1] == "--" {
        &args[2..]
    } else {
        &args[1..]
    };
    run_temp_binary(&args[0], false, extra)
}

fn cmd_test(args: &[String]) -> i32 {
    if args.len() > 1 {
        eprintln!("usage: monster test [file.mon]");
        return 2;
    }
    let Ok(entry) = resolve_entry_arg(args.first().map(|s| s.as_str())) else {
        return 2;
    };
    run_temp_binary(&entry, true, &[])
}

fn cmd_fmt(args: &[String]) -> i32 {
    let mut file: Option<&str> = None;
    let mut check_only = false;
    for arg in args {
        if arg == "--check" {
            check_only = true;
        } else if file.is_none() {
            file = Some(arg);
        } else {
            eprintln!("unexpected argument `{}`", arg);
            return 2;
        }
    }
    let Some(file) = file else {
        eprintln!("usage: monster fmt <file.mon> [--check]");
        return 2;
    };
    let Ok(src) = read_source(file) else {
        return 1;
    };
    match fmt::format_source(&src) {
        Ok(formatted) => {
            if check_only {
                if formatted == src {
                    0
                } else {
                    eprintln!("needs formatting: {}", file);
                    1
                }
            } else {
                if formatted != src {
                    if let Err(e) = fs::write(file, &formatted) {
                        eprintln!("error: could not write `{}`: {}", file, e);
                        return 1;
                    }
                    println!("formatted: {}", file);
                }
                0
            }
        }
        Err(diags) => {
            eprint!("{}", diags.to_human(file, &src));
            1
        }
    }
}

fn cmd_ctx(args: &[String]) -> i32 {
    if args.len() > 1 {
        eprintln!("usage: monster ctx [file.mon]");
        return 2;
    }
    let Ok(entry) = resolve_entry_arg(args.first().map(|s| s.as_str())) else {
        return 2;
    };
    let src = fs::read_to_string(&entry).unwrap_or_default();
    let (program, _checked, diags) = analyze_file(&entry);
    if diags.has_errors() {
        eprint!("{}", diags.to_human(&entry, &src));
        return 1;
    }

    println!("# monster-ctx: {}", entry);
    for item in &program.items {
        match item {
            Item::Import(imp) => {
                let alias = imp
                    .alias
                    .as_ref()
                    .map(|a| format!(" as {}", a))
                    .unwrap_or_default();
                println!("import \"{}\"{}", imp.path, alias);
            }
            Item::TypeAlias(t) => {
                let p = if t.is_pub { "pub " } else { "" };
                let d = if t.distinct { "distinct " } else { "" };
                let r = match &t.refinement {
                    Some(Refinement::Range { min, max, inclusive, .. }) => {
                        let op = if *inclusive { "..=" } else { ".." };
                        format!(" where {}{}{}", min, op, max)
                    }
                    Some(Refinement::Predicate { target, op, value, .. }) => {
                        let tgt = match target {
                            RefineTarget::It => "it",
                            RefineTarget::Len => "len",
                        };
                        let ops = match op {
                            BinOp::Eq => "==",
                            BinOp::Neq => "!=",
                            BinOp::Lt => "<",
                            BinOp::Lte => "<=",
                            BinOp::Gt => ">",
                            BinOp::Gte => ">=",
                            _ => "?",
                        };
                        format!(" where {} {} {}", tgt, ops, value)
                    }
                    None => String::new(),
                };
                println!("{}type {} = {}{}{}", p, t.name, d, fmt_type_expr(&t.base), r);
            }
            Item::Struct(s) => {
                let p = if s.is_pub { "pub " } else { "" };
                let tp = fmt_type_params(&s.type_params);
                let fields: Vec<String> = s
                    .fields
                    .iter()
                    .map(|f| format!("{}: {}", f.name, fmt_type_expr(&f.ty)))
                    .collect();
                println!("{}struct {}{} {{ {} }}", p, s.name, tp, fields.join(", "));
            }
            Item::Enum(e) => {
                let p = if e.is_pub { "pub " } else { "" };
                let tp = fmt_type_params(&e.type_params);
                let vars: Vec<String> = e
                    .variants
                    .iter()
                    .map(|v| {
                        if v.fields.is_empty() {
                            v.name.clone()
                        } else {
                            let fs: Vec<String> = v
                                .fields
                                .iter()
                                .map(|f| format!("{}: {}", f.name, fmt_type_expr(&f.ty)))
                                .collect();
                            format!("{}({})", v.name, fs.join(", "))
                        }
                    })
                    .collect();
                println!("{}enum {}{} {{ {} }}", p, e.name, tp, vars.join(" | "));
            }
            Item::ErrorDecl(e) => {
                let p = if e.is_pub { "pub " } else { "" };
                let vars: Vec<String> = e
                    .variants
                    .iter()
                    .map(|v| {
                        if v.fields.is_empty() {
                            v.name.clone()
                        } else {
                            let fs: Vec<String> = v
                                .fields
                                .iter()
                                .map(|f| format!("{}: {}", f.name, fmt_type_expr(&f.ty)))
                                .collect();
                            format!("{}({})", v.name, fs.join(", "))
                        }
                    })
                    .collect();
                println!("{}error {} {{ {} }}", p, e.name, vars.join(" | "));
            }
            Item::Trait(tr) => {
                let p = if tr.is_pub { "pub " } else { "" };
                let ms: Vec<String> = tr
                    .methods
                    .iter()
                    .map(|m| fmt_sig(&m.name, &[], &m.params, m.ret_type.as_ref(), m.err_type.as_ref(), &m.uses))
                    .collect();
                println!("{}trait {} {{ {} }}", p, tr.name, ms.join("; "));
            }
            Item::Impl(im) => {
                let tp = fmt_type_params(&im.type_params);
                let hdr = match &im.trait_name {
                    Some(t) => format!("impl{} {} for {}", tp, t, fmt_type_expr(&im.target)),
                    None => format!("impl{} {}", tp, fmt_type_expr(&im.target)),
                };
                let ms: Vec<String> = im
                    .methods
                    .iter()
                    .map(|m| fmt_sig(&m.name, &m.type_params, &m.params, m.ret_type.as_ref(), m.err_type.as_ref(), &m.uses))
                    .collect();
                println!("{} {{ {} }}", hdr, ms.join("; "));
            }
            Item::Fn(f) => {
                let p = if f.is_pub { "pub " } else { "" };
                println!(
                    "{}{}",
                    p,
                    fmt_sig(
                        &f.name,
                        &f.type_params,
                        &f.params,
                        f.ret_type.as_ref(),
                        f.err_type.as_ref(),
                        &f.uses
                    )
                );
            }
            Item::ExternFn(ef) => {
                let p = if ef.is_pub { "pub " } else { "" };
                let cname = ef
                    .c_name
                    .as_ref()
                    .map(|c| format!(" \"{}\"", c))
                    .unwrap_or_default();
                let ps: Vec<String> = ef
                    .params
                    .iter()
                    .map(|par| format!("{}: {}", par.name, fmt_type_expr(&par.ty)))
                    .collect();
                let ret = ef
                    .ret_type
                    .as_ref()
                    .map(fmt_type_expr)
                    .unwrap_or_else(|| "Unit".into());
                println!("{}extern{} fn {}({}) -> {}", p, cname, ef.name, ps.join(", "), ret);
            }
            Item::Test(t) => {
                println!("test \"{}\"", t.name);
            }
        }
    }
    0
}

fn fmt_type_params(tps: &[TypeParam]) -> String {
    if tps.is_empty() {
        return String::new();
    }
    let parts: Vec<String> = tps
        .iter()
        .map(|tp| match &tp.bound {
            Some(b) => format!("{}: {}", tp.name, b),
            None => tp.name.clone(),
        })
        .collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_sig(
    name: &str,
    tps: &[TypeParam],
    params: &[monster::ast::Param],
    ret_type: Option<&monster::ast::TypeExpr>,
    err_type: Option<&monster::ast::TypeExpr>,
    uses: &[String],
) -> String {
    let ps: Vec<String> = params
        .iter()
        .map(|p| {
            if p.name == "self" {
                if p.is_mut { "mut self".into() } else { "self".into() }
            } else {
                let m = if p.is_mut { "mut " } else { "" };
                format!("{}{}: {}", m, p.name, fmt_type_expr(&p.ty))
            }
        })
        .collect();
    let ret = ret_type
        .map(fmt_type_expr)
        .unwrap_or_else(|| "Unit".into());
    let err = err_type
        .map(|e| format!(" ! {}", fmt_type_expr(e)))
        .unwrap_or_default();
    let u = if uses.is_empty() {
        String::new()
    } else {
        format!(" uses ({})", uses.join(", "))
    };
    format!("fn {}{}({}) -> {}{}{}", name, fmt_type_params(tps), ps.join(", "), ret, err, u)
}

fn fmt_type_expr(ty: &monster::ast::TypeExpr) -> String {
    match ty {
        monster::ast::TypeExpr::Unit(_) => "Unit".into(),
        monster::ast::TypeExpr::Fn { params, ret, .. } => {
            let ps: Vec<String> = params.iter().map(fmt_type_expr).collect();
            format!("fn({}) -> {}", ps.join(", "), fmt_type_expr(ret))
        }
        monster::ast::TypeExpr::Tuple { elems, .. } => {
            let ps: Vec<String> = elems.iter().map(fmt_type_expr).collect();
            format!("({})", ps.join(", "))
        }
        monster::ast::TypeExpr::Named { name, args, .. } => {
            if args.is_empty() {
                name.clone()
            } else {
                let ps: Vec<String> = args.iter().map(fmt_type_expr).collect();
                format!("{}[{}]", name, ps.join(", "))
            }
        }
    }
}
