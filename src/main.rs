use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command};

use monster::ast::{Item, Program, Refinement, RefineTarget, BinOp};
use monster::checker;
use monster::codegen;
use monster::diag::DiagnosticBag;
use monster::fmt;
use monster::lexer;
use monster::parser;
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
        "monster v0.1.0 — AI-agent-native compiled language

USAGE:
  monster check <file.mon> [--json]     Type, refinement, and effect check
  monster build <file.mon> [-o <bin>]   Compile to native binary via C11 + gcc
  monster run   <file.mon>              Compile and run main()
  monster test  <file.mon>              Compile and run all inline test blocks
  monster fmt   <file.mon> [--check]    Format to canonical Monster style
  monster ctx   <file.mon>              Print compact API & contract summary for AI agents"
    );
}

fn read_source(file: &str) -> Result<String, i32> {
    fs::read_to_string(file).map_err(|e| {
        eprintln!("error: could not read `{}`: {}", file, e);
        1
    })
}

fn analyze(src: &str) -> (Program, Option<CheckedProgram>, DiagnosticBag) {
    let (tokens, mut diags) = lexer::tokenize(src);
    if diags.has_errors() {
        return (Program { items: Vec::new() }, None, diags);
    }
    let (program, parse_diags) = parser::parse(&tokens);
    diags.extend(parse_diags);
    if diags.has_errors() {
        return (program, None, diags);
    }
    let (checked, check_diags) = checker::check(&program);
    diags.extend(check_diags);
    (program, Some(checked), diags)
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
    let Some(file) = file else {
        eprintln!("usage: monster check <file.mon> [--json]");
        return 2;
    };
    let Ok(src) = read_source(file) else {
        return 1;
    };

    let (_prog, _checked, diags) = analyze(&src);
    if json {
        print!("{}", diags.to_json(file));
    } else if diags.has_errors() {
        eprint!("{}", diags.to_human(file, &src));
    } else {
        println!("ok: {}", file);
    }

    if diags.has_errors() { 1 } else { 0 }
}

fn compile_to_native(file: &str, out_bin: &Path, test_mode: bool) -> Result<(), i32> {
    let src = read_source(file)?;
    let (_prog, checked, diags) = analyze(&src);
    if diags.has_errors() {
        eprint!("{}", diags.to_human(file, &src));
        return Err(1);
    }
    let Some(checked) = checked else {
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

    let status = Command::new("gcc")
        .arg("-std=c11")
        .arg("-O2")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Wno-unused-parameter")
        .arg("-Wno-unused-function")
        .arg("-Wno-unused-variable")
        .arg("-o")
        .arg(out_bin)
        .arg(&c_path)
        .status();

    let _ = fs::remove_file(&c_path);

    match status {
        Ok(s) if s.success() => Ok(()),
        Ok(s) => {
            eprintln!("error: gcc exited with status {:?}", s.code());
            Err(1)
        }
        Err(e) => {
            eprintln!("error: failed to invoke gcc: {}", e);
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
    let Some(file) = file else {
        eprintln!("usage: monster build <file.mon> [-o <bin>]");
        return 2;
    };

    let default_out = Path::new(file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("a.out")
        .to_string();
    let out_path = PathBuf::from(out.unwrap_or(&default_out));

    match compile_to_native(file, &out_path, false) {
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
        eprintln!("usage: monster run <file.mon> [-- args...]");
        return 2;
    }
    let extra = if args.len() > 1 && args[1] == "--" {
        &args[2..]
    } else {
        &args[1..]
    };
    run_temp_binary(&args[0], false, extra)
}

fn cmd_test(args: &[String]) -> i32 {
    if args.len() != 1 {
        eprintln!("usage: monster test <file.mon>");
        return 2;
    }
    run_temp_binary(&args[0], true, &[])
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
    if args.len() != 1 {
        eprintln!("usage: monster ctx <file.mon>");
        return 2;
    }
    let file = &args[0];
    let Ok(src) = read_source(file) else {
        return 1;
    };
    let (program, _checked, diags) = analyze(&src);
    if diags.has_errors() {
        eprint!("{}", diags.to_human(file, &src));
        return 1;
    }

    println!("# monster-ctx: {}", file);
    for item in &program.items {
        match item {
            Item::TypeAlias(t) => {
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
                println!("type {} = {}{}{}", t.name, d, fmt_type_expr(&t.base), r);
            }
            Item::Struct(s) => {
                let fields: Vec<String> = s
                    .fields
                    .iter()
                    .map(|f| format!("{}: {}", f.name, fmt_type_expr(&f.ty)))
                    .collect();
                println!("struct {} {{ {} }}", s.name, fields.join(", "));
            }
            Item::Enum(e) => {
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
                println!("enum {} {{ {} }}", e.name, vars.join(" | "));
            }
            Item::ErrorDecl(e) => {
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
                println!("error {} {{ {} }}", e.name, vars.join(" | "));
            }
            Item::Fn(f) => {
                let params: Vec<String> = f
                    .params
                    .iter()
                    .map(|p| format!("{}: {}", p.name, fmt_type_expr(&p.ty)))
                    .collect();
                let ret = f
                    .ret_type
                    .as_ref()
                    .map(fmt_type_expr)
                    .unwrap_or_else(|| "Unit".into());
                let err = f
                    .err_type
                    .as_ref()
                    .map(|e| format!(" ! {}", fmt_type_expr(e)))
                    .unwrap_or_default();
                let uses = if f.uses.is_empty() {
                    String::new()
                } else {
                    format!(" uses ({})", f.uses.join(", "))
                };
                println!("fn {}({}) -> {}{}{}", f.name, params.join(", "), ret, err, uses);
            }
            Item::Test(t) => {
                println!("test \"{}\"", t.name);
            }
        }
    }
    0
}

fn fmt_type_expr(ty: &monster::ast::TypeExpr) -> String {
    match ty {
        monster::ast::TypeExpr::Unit(_) => "Unit".into(),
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
