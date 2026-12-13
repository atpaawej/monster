use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use crate::module;

const GITIGNORE_TEMPLATE: &str = ".monster/\ntarget/\n*.out\n";

fn default_main_mon() -> &'static str {
    "fn main() uses (Io) {\n    Io.println(\"Hello, Monster!\")\n}\n"
}

fn default_manifest_toml(name: &str) -> String {
    format!(
        "[package]\nname = \"{}\"\nversion = \"0.1.0\"\nentry = \"src/main.mon\"\n\n[dependencies]\n",
        escape_toml_string(name)
    )
}

fn escape_toml_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn validate_project_name(name: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err("project name cannot be empty".to_string());
    }
    if name.starts_with('-') {
        return Err(format!("invalid project name `{}`: cannot start with `-`", name));
    }
    if name.contains('/') || name.contains('\\') || name == "." || name == ".." {
        return Err(format!(
            "invalid project name `{}`: must be a single directory name",
            name
        ));
    }
    let mut comps = Path::new(name).components();
    match (comps.next(), comps.next()) {
        (Some(Component::Normal(_)), None) => Ok(()),
        _ => Err(format!("invalid project name `{}`", name)),
    }
}

/// Core implementation of `monster new <name>` rooted at `parent_dir`.
pub(crate) fn new_project_at(parent_dir: &Path, name: &str) -> Result<PathBuf, String> {
    validate_project_name(name)?;
    let root = parent_dir.join(name);
    if root.exists() {
        return Err(format!("destination `{}` already exists", root.display()));
    }

    let src_dir = root.join("src");
    fs::create_dir_all(&src_dir)
        .map_err(|e| format!("failed to create `{}`: {}", src_dir.display(), e))?;

    fs::write(root.join("monster.toml"), default_manifest_toml(name))
        .map_err(|e| format!("failed to write monster.toml: {}", e))?;
    fs::write(src_dir.join("main.mon"), default_main_mon())
        .map_err(|e| format!("failed to write src/main.mon: {}", e))?;
    fs::write(root.join(".gitignore"), GITIGNORE_TEMPLATE)
        .map_err(|e| format!("failed to write .gitignore: {}", e))?;

    Ok(root)
}

/// Create a new Monster project directory `<name>` with `monster.toml`, `src/main.mon`, and `.gitignore`.
pub fn cmd_new(name: &str) -> i32 {
    match new_project_at(Path::new("."), name) {
        Ok(_) => {
            println!("Created Monster project `{}`:", name);
            println!("  {}/monster.toml", name);
            println!("  {}/src/main.mon", name);
            println!("  {}/.gitignore", name);
            println!();
            println!("Next steps:");
            println!("  cd {}", name);
            println!("  monster run");
            0
        }
        Err(err) => {
            eprintln!("error: {}", err);
            1
        }
    }
}

/// Core implementation of `monster init` inside `dir`.
pub(crate) fn init_project_at(dir: &Path) -> Result<Vec<String>, String> {
    let mut created = Vec::new();
    let manifest_path = dir.join("monster.toml");

    if !manifest_path.exists() {
        let canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
        let name = canon
            .file_name()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("monster_app");
        fs::write(&manifest_path, default_manifest_toml(name))
            .map_err(|e| format!("failed to write `{}`: {}", manifest_path.display(), e))?;
        created.push("monster.toml".to_string());
    }

    let main_path = dir.join("src").join("main.mon");
    if !main_path.exists() {
        if let Some(parent) = main_path.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create `{}`: {}", parent.display(), e))?;
        }
        fs::write(&main_path, default_main_mon())
            .map_err(|e| format!("failed to write `{}`: {}", main_path.display(), e))?;
        created.push("src/main.mon".to_string());
    }

    Ok(created)
}

/// Initialize `monster.toml` and `src/main.mon` (if missing) in the current directory.
pub fn cmd_init() -> i32 {
    match init_project_at(Path::new(".")) {
        Ok(created) => {
            if created.is_empty() {
                println!("Monster project already initialized (monster.toml and src/main.mon exist).");
            } else {
                for item in created {
                    println!("created: {}", item);
                }
            }
            0
        }
        Err(err) => {
            eprintln!("error: {}", err);
            1
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum DepSource {
    Local(String),
    Git(String),
}

impl DepSource {
    fn stored_spec(&self) -> &str {
        match self {
            DepSource::Local(p) | DepSource::Git(p) => p.as_str(),
        }
    }
}

fn is_git_url(spec: &str) -> bool {
    if spec.starts_with("./") || spec.starts_with("../") || spec.starts_with('/') {
        return false;
    }
    spec.starts_with("https://")
        || spec.starts_with("http://")
        || spec.starts_with("ssh://")
        || spec.starts_with("git://")
        || spec.starts_with("git@")
        || spec.ends_with(".git")
}

fn is_github_slug(spec: &str) -> bool {
    if spec.starts_with('.') || spec.starts_with('/') || spec.contains('\\') || spec.contains(':') {
        return false;
    }
    let parts: Vec<&str> = spec.split('/').collect();
    parts.len() == 2
        && !parts[0].is_empty()
        && !parts[1].is_empty()
        && parts[0] != "."
        && parts[0] != ".."
        && parts[1] != "."
        && parts[1] != ".."
}

fn classify_spec(project_dir: &Path, spec: &str) -> Result<(String, DepSource), String> {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return Err("dependency specification cannot be empty".to_string());
    }

    if is_git_url(trimmed) {
        let pkg_name = extract_git_pkg_name(trimmed)?;
        return Ok((pkg_name, DepSource::Git(trimmed.to_string())));
    }

    let explicit_local = trimmed.starts_with("./")
        || trimmed.starts_with("../")
        || trimmed.starts_with('/')
        || trimmed.starts_with('\\');

    if !explicit_local && !project_dir.join(trimmed).exists() && is_github_slug(trimmed) {
        let url = format!("https://github.com/{}", trimmed);
        let pkg_name = extract_git_pkg_name(&url)?;
        return Ok((pkg_name, DepSource::Git(url)));
    }

    let candidate = if Path::new(trimmed).is_absolute() {
        PathBuf::from(trimmed)
    } else {
        project_dir.join(trimmed)
    };
    if !candidate.exists() {
        return Err(format!("local dependency path `{}` does not exist", trimmed));
    }
    if !candidate.is_dir() {
        return Err(format!(
            "local dependency path `{}` is not a directory",
            trimmed
        ));
    }
    let canon = fs::canonicalize(&candidate).unwrap_or(candidate);
    let pkg_name = canon
        .file_name()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("could not determine package name from `{}`", trimmed))?
        .to_string();

    Ok((pkg_name, DepSource::Local(trimmed.to_string())))
}

fn extract_git_pkg_name(url: &str) -> Result<String, String> {
    let no_slash = url.trim_end_matches('/');
    let last = no_slash
        .rsplit(['/', ':'])
        .next()
        .unwrap_or("")
        .strip_suffix(".git")
        .unwrap_or_else(|| no_slash.rsplit(['/', ':']).next().unwrap_or(""));
    if last.is_empty() || last == "." || last == ".." {
        return Err(format!("could not determine package name from `{}`", url));
    }
    Ok(last.to_string())
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst)
        .map_err(|e| format!("failed to create `{}`: {}", dst.display(), e))?;
    let entries = fs::read_dir(src)
        .map_err(|e| format!("failed to read `{}`: {}", src.display(), e))?;
    for entry_res in entries {
        let entry = entry_res.map_err(|e| format!("read_dir error: {}", e))?;
        let file_name = entry.file_name();
        let name_str = file_name.to_string_lossy();
        if matches!(name_str.as_ref(), ".git" | ".monster" | "target") {
            continue;
        }
        let src_path = entry.path();
        let dst_path = dst.join(&file_name);
        let file_type = entry
            .file_type()
            .map_err(|e| format!("stat error on `{}`: {}", src_path.display(), e))?;
        if file_type.is_dir() {
            copy_dir_recursive(&src_path, &dst_path)?;
        } else if file_type.is_file() {
            fs::copy(&src_path, &dst_path).map_err(|e| {
                format!(
                    "failed to copy `{}` to `{}`: {}",
                    src_path.display(),
                    dst_path.display(),
                    e
                )
            })?;
        } else if file_type.is_symlink() {
            let target_meta = fs::metadata(&src_path);
            if let Ok(m) = target_meta {
                if m.is_dir() {
                    copy_dir_recursive(&src_path, &dst_path)?;
                } else if m.is_file() {
                    fs::copy(&src_path, &dst_path).map_err(|e| {
                        format!(
                            "failed to copy `{}` to `{}`: {}",
                            src_path.display(),
                            dst_path.display(),
                            e
                        )
                    })?;
                }
            }
        }
    }
    Ok(())
}

fn install_dep_source(project_dir: &Path, pkg_name: &str, src: &DepSource, force_replace: bool) -> Result<PathBuf, String> {
    let deps_dir = project_dir.join(".monster").join("deps");
    fs::create_dir_all(&deps_dir)
        .map_err(|e| format!("failed to create `{}`: {}", deps_dir.display(), e))?;
    let dest = deps_dir.join(pkg_name);

    if dest.exists() {
        if !force_replace {
            return Ok(dest);
        }
        fs::remove_dir_all(&dest)
            .map_err(|e| format!("failed to clean `{}`: {}", dest.display(), e))?;
    }

    match src {
        DepSource::Local(rel_or_abs) => {
            let src_path = if Path::new(rel_or_abs).is_absolute() {
                PathBuf::from(rel_or_abs)
            } else {
                project_dir.join(rel_or_abs)
            };
            if !src_path.is_dir() {
                return Err(format!(
                    "dependency `{}` path `{}` does not exist or is not a directory",
                    pkg_name,
                    src_path.display()
                ));
            }
            copy_dir_recursive(&src_path, &dest)?;
        }
        DepSource::Git(url) => {
            let status = Command::new("git")
                .arg("clone")
                .arg("--depth")
                .arg("1")
                .arg(url)
                .arg(&dest)
                .status()
                .map_err(|e| format!("failed to invoke `git`: {}", e))?;
            if !status.success() {
                return Err(format!(
                    "`git clone --depth 1 {}` failed with status {:?}",
                    url,
                    status.code()
                ));
            }
        }
    }

    Ok(dest)
}

fn parse_dependencies_from_manifest(manifest_path: &Path) -> Result<BTreeMap<String, String>, String> {
    let content = fs::read_to_string(manifest_path)
        .map_err(|e| format!("could not read `{}`: {}", manifest_path.display(), e))?;
    let mut deps = BTreeMap::new();
    let mut in_deps = false;

    for (idx, raw_line) in content.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line.starts_with('[') {
            let header = strip_toml_comment(line);
            if header.starts_with('[') && header.ends_with(']') {
                let sec = header[1..header.len() - 1].trim();
                in_deps = sec == "dependencies";
            }
            continue;
        }
        if !in_deps {
            continue;
        }
        let Some((raw_key, raw_val)) = line.split_once('=') else {
            return Err(format!(
                "{}:{}: invalid dependency entry `{}`",
                manifest_path.display(),
                idx + 1,
                line
            ));
        };
        let key = raw_key.trim();
        let val = parse_quoted_value(raw_val).ok_or_else(|| {
            format!(
                "{}:{}: dependency `{}` value must be a quoted string",
                manifest_path.display(),
                idx + 1,
                key
            )
        })?;
        deps.insert(key.to_string(), val);
    }

    Ok(deps)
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

fn parse_quoted_value(raw: &str) -> Option<String> {
    let s = raw.trim_start();
    if let Some(rest) = s.strip_prefix('"') {
        let mut out = String::new();
        let mut chars = rest.char_indices();
        while let Some((_, ch)) = chars.next() {
            match ch {
                '"' => return Some(out),
                '\\' => {
                    let (_, esc) = chars.next()?;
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
        None
    } else if let Some(rest) = s.strip_prefix('\'') {
        let end = rest.find('\'')?;
        Some(rest[..end].to_string())
    } else {
        None
    }
}

fn upsert_dependency_in_manifest(
    manifest_path: &Path,
    pkg_name: &str,
    spec_value: &str,
) -> Result<(), String> {
    let content = fs::read_to_string(manifest_path)
        .map_err(|e| format!("could not read `{}`: {}", manifest_path.display(), e))?;
    let assignment = format!("{} = \"{}\"", pkg_name, escape_toml_string(spec_value));

    let mut lines: Vec<String> = content.lines().map(|l| l.to_string()).collect();
    let mut deps_header_idx: Option<usize> = None;
    let mut deps_end_idx: Option<usize> = None;
    let mut existing_key_idx: Option<usize> = None;

    for (i, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if trimmed.starts_with('[') {
            let header = strip_toml_comment(trimmed);
            if header.starts_with('[') && header.ends_with(']') {
                let sec = header[1..header.len() - 1].trim();
                if sec == "dependencies" {
                    deps_header_idx = Some(i);
                } else if deps_header_idx.is_some() && deps_end_idx.is_none() {
                    deps_end_idx = Some(i);
                }
            }
            continue;
        }
        if deps_header_idx.is_some() && deps_end_idx.is_none() {
            if let Some((k, _)) = trimmed.split_once('=') {
                if k.trim() == pkg_name {
                    existing_key_idx = Some(i);
                }
            }
        }
    }

    if let Some(idx) = existing_key_idx {
        lines[idx] = assignment;
    } else if let Some(hdr) = deps_header_idx {
        let insert_at = deps_end_idx.unwrap_or(lines.len());
        // Insert right after last non-empty line inside [dependencies]
        let mut pos = insert_at;
        while pos > hdr + 1 && lines[pos - 1].trim().is_empty() {
            pos -= 1;
        }
        lines.insert(pos, assignment);
    } else {
        if !lines.is_empty() && !lines.last().map(|l| l.is_empty()).unwrap_or(false) {
            lines.push(String::new());
        }
        lines.push("[dependencies]".to_string());
        lines.push(assignment);
    }

    let mut out = lines.join("\n");
    out.push('\n');
    fs::write(manifest_path, out)
        .map_err(|e| format!("failed to write `{}`: {}", manifest_path.display(), e))
}

fn read_git_rev(dep_dir: &Path) -> Option<String> {
    if !dep_dir.join(".git").exists() {
        return None;
    }
    let out = Command::new("git")
        .arg("-C")
        .arg(dep_dir)
        .arg("rev-parse")
        .arg("HEAD")
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let rev = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if rev.is_empty() {
        None
    } else {
        Some(rev)
    }
}

fn write_lockfile(project_dir: &Path, deps: &BTreeMap<String, String>) -> Result<(), String> {
    let mut out = String::from("# This file is automatically generated by Monster.\nversion = 1\n");
    for (name, source) in deps {
        let dep_dir = project_dir.join(".monster").join("deps").join(name);
        let kind = if is_git_url(source) || is_github_slug(source) {
            "git"
        } else {
            "path"
        };
        out.push('\n');
        out.push_str("[[package]]\n");
        out.push_str(&format!("name = \"{}\"\n", escape_toml_string(name)));
        out.push_str(&format!("source = \"{}\"\n", escape_toml_string(source)));
        out.push_str(&format!("kind = \"{}\"\n", kind));
        if let Some(rev) = read_git_rev(&dep_dir) {
            out.push_str(&format!("rev = \"{}\"\n", escape_toml_string(&rev)));
        }
    }

    let lock_path = project_dir.join("monster.lock");
    fs::write(&lock_path, out)
        .map_err(|e| format!("failed to write `{}`: {}", lock_path.display(), e))
}

/// Core implementation of `monster add <spec>` rooted at `project_dir`.
pub(crate) fn add_dependency_at(project_dir: &Path, spec: &str) -> Result<(String, String), String> {
    let manifest_path = project_dir.join("monster.toml");
    if !manifest_path.exists() {
        return Err(format!(
            "could not find `{}` (run `monster init` first)",
            manifest_path.display()
        ));
    }
    let _ = module::load_manifest(project_dir)?;

    let (pkg_name, source) = classify_spec(project_dir, spec)?;
    install_dep_source(project_dir, &pkg_name, &source, true)?;
    upsert_dependency_in_manifest(&manifest_path, &pkg_name, source.stored_spec())?;

    let deps = parse_dependencies_from_manifest(&manifest_path)?;
    write_lockfile(project_dir, &deps)?;

    Ok((pkg_name, source.stored_spec().to_string()))
}

/// Add a dependency (local path or GitHub URL/slug) to `monster.toml`, install into `.monster/deps/`, and update `monster.lock`.
pub fn cmd_add(spec: &str) -> i32 {
    match add_dependency_at(Path::new("."), spec) {
        Ok((name, source)) => {
            println!("added `{}` ({}) -> .monster/deps/{}", name, source, name);
            0
        }
        Err(err) => {
            eprintln!("error: {}", err);
            1
        }
    }
}

/// Core implementation of `monster install` rooted at `project_dir`.
pub(crate) fn install_dependencies_at(project_dir: &Path) -> Result<Vec<(String, bool)>, String> {
    let manifest_path = project_dir.join("monster.toml");
    if !manifest_path.exists() {
        return Err(format!(
            "could not find `{}` (run `monster init` first)",
            manifest_path.display()
        ));
    }
    let _ = module::load_manifest(project_dir)?;

    let deps = parse_dependencies_from_manifest(&manifest_path)?;
    let mut results = Vec::new();
    for (pkg_name, spec) in &deps {
        let dest = project_dir.join(".monster").join("deps").join(pkg_name);
        if dest.is_dir() {
            results.push((pkg_name.clone(), false));
            continue;
        }
        let source = if is_git_url(spec) {
            DepSource::Git(spec.clone())
        } else if !spec.starts_with("./")
            && !spec.starts_with("../")
            && !spec.starts_with('/')
            && !project_dir.join(spec).exists()
            && is_github_slug(spec)
        {
            DepSource::Git(format!("https://github.com/{}", spec))
        } else {
            DepSource::Local(spec.clone())
        };
        install_dep_source(project_dir, pkg_name, &source, false)?;
        results.push((pkg_name.clone(), true));
    }

    write_lockfile(project_dir, &deps)?;
    Ok(results)
}

/// Install missing dependencies listed in `monster.toml` into `.monster/deps/` and write `monster.lock`.
pub fn cmd_install() -> i32 {
    match install_dependencies_at(Path::new(".")) {
        Ok(installed) => {
            if installed.is_empty() {
                println!("no dependencies declared in monster.toml");
            } else {
                for (name, freshly_installed) in installed {
                    if freshly_installed {
                        println!("installed: {} -> .monster/deps/{}", name, name);
                    } else {
                        println!("up-to-date: {}", name);
                    }
                }
            }
            0
        }
        Err(err) => {
            eprintln!("error: {}", err);
            1
        }
    }
}

/// Walk upward from `from_dir` looking for `.monster/deps/<pkg>`.
///
/// Examples:
/// - `import "jsonx"` -> `.monster/deps/jsonx/src/lib.mon`, `.monster/deps/jsonx/lib.mon`,
///   or `monster.toml`'s `entry`.
/// - `import "jsonx/sub.mon"` -> `.monster/deps/jsonx/sub.mon` (or `src/sub.mon`).
pub fn resolve_package_import(import_path: &str, from_dir: &Path) -> Option<PathBuf> {
    if import_path.is_empty() || import_path.starts_with('.') || import_path.starts_with('/') {
        return None;
    }

    let (pkg_name, subpath) = match import_path.split_once('/') {
        Some((pkg, sub)) => {
            if pkg.is_empty() || sub.is_empty() {
                return None;
            }
            (pkg, Some(sub))
        }
        None => (import_path, None),
    };

    let start = fs::canonicalize(from_dir).unwrap_or_else(|_| from_dir.to_path_buf());
    let mut cur: Option<&Path> = Some(start.as_path());

    while let Some(dir) = cur {
        let dep_dir = dir.join(".monster").join("deps").join(pkg_name);
        if dep_dir.is_dir() {
            if let Some(sub) = subpath {
                let direct = dep_dir.join(sub);
                if direct.is_file() {
                    return Some(direct);
                }
                let in_src = dep_dir.join("src").join(sub);
                if in_src.is_file() {
                    return Some(in_src);
                }
            } else {
                let src_lib = dep_dir.join("src").join("lib.mon");
                if src_lib.is_file() {
                    return Some(src_lib);
                }
                let root_lib = dep_dir.join("lib.mon");
                if root_lib.is_file() {
                    return Some(root_lib);
                }
                if let Ok(manifest) = module::load_manifest(&dep_dir) {
                    let entry = dep_dir.join(&manifest.entry);
                    if entry.is_file() {
                        return Some(entry);
                    }
                }
            }
        }
        cur = dir.parent();
    }

    None
}

fn is_safe_lib_name(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with('-')
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '+' | '.'))
}

fn find_toml_array_end(s: &str) -> Option<usize> {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for (i, ch) in s.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if in_double {
            match ch {
                '\\' => escaped = true,
                '"' => in_double = false,
                _ => {}
            }
        } else if in_single {
            if ch == '\'' {
                in_single = false;
            }
        } else {
            match ch {
                '"' => in_double = true,
                '\'' => in_single = true,
                ']' => return Some(i),
                _ => {}
            }
        }
    }
    None
}

fn parse_toml_string_array_inner(inner: &str) -> Vec<String> {
    let mut items = Vec::new();
    let mut rest = inner;
    loop {
        rest = rest.trim_start_matches(|c: char| c.is_whitespace() || c == ',');
        if rest.is_empty() {
            break;
        }
        if let Some(after_quote) = rest.strip_prefix('"') {
            let mut val = String::new();
            let mut chars = after_quote.char_indices();
            let mut end_idx = None;
            while let Some((i, ch)) = chars.next() {
                match ch {
                    '"' => {
                        end_idx = Some(i + 1);
                        break;
                    }
                    '\\' => {
                        let Some((_, esc)) = chars.next() else {
                            break;
                        };
                        match esc {
                            '"' => val.push('"'),
                            '\\' => val.push('\\'),
                            'n' => val.push('\n'),
                            'r' => val.push('\r'),
                            't' => val.push('\t'),
                            other => {
                                val.push('\\');
                                val.push(other);
                            }
                        }
                    }
                    other => val.push(other),
                }
            }
            let Some(idx) = end_idx else {
                break;
            };
            items.push(val);
            rest = &after_quote[idx..];
        } else if let Some(after_quote) = rest.strip_prefix('\'') {
            let Some(end_idx) = after_quote.find('\'') else {
                break;
            };
            items.push(after_quote[..end_idx].to_string());
            rest = &after_quote[end_idx + 1..];
        } else {
            break;
        }
    }
    items
}

fn parse_build_libs_from_manifest(manifest_path: &Path) -> Vec<String> {
    let Ok(content) = fs::read_to_string(manifest_path) else {
        return Vec::new();
    };
    let mut libs = Vec::new();
    let mut in_build = false;
    let mut collecting_libs: Option<String> = None;

    for raw_line in content.lines() {
        let line = strip_toml_comment(raw_line.trim());
        if line.is_empty() {
            continue;
        }

        if let Some(ref mut buf) = collecting_libs {
            buf.push(' ');
            buf.push_str(line);
            if let Some(end_idx) = find_toml_array_end(buf) {
                let inner = &buf[1..end_idx];
                libs.extend(parse_toml_string_array_inner(inner));
                collecting_libs = None;
            }
            continue;
        }

        if line.starts_with('[') && line.ends_with(']') {
            let sec = line[1..line.len() - 1].trim();
            in_build = sec == "build";
            continue;
        }

        if !in_build {
            continue;
        }

        let Some((raw_key, raw_val)) = line.split_once('=') else {
            continue;
        };
        if raw_key.trim() != "libs" {
            continue;
        }
        let val = raw_val.trim();
        if !val.starts_with('[') {
            continue;
        }
        if let Some(end_idx) = find_toml_array_end(val) {
            libs.extend(parse_toml_string_array_inner(&val[1..end_idx]));
        } else {
            collecting_libs = Some(val.to_string());
        }
    }

    libs
}

/// Walk upward from `entry_file`'s parent directory to find the project's `monster.toml`,
/// then parse `[build]` `libs = [...]` from the root `monster.toml` and any
/// `.monster/deps/*/monster.toml` manifests.
///
/// Each library name is validated (non-empty and consisting of ASCII alphanumeric, `_`, `-`,
/// `+`, `.`, not starting with `-`) and deduplicated while preserving order.
pub fn collect_build_libs(entry_file: &Path) -> Vec<String> {
    let raw_dir = match entry_file.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let start = fs::canonicalize(raw_dir).unwrap_or_else(|_| raw_dir.to_path_buf());

    let mut project_root: Option<PathBuf> = None;
    let mut fallback_deps_root: Option<PathBuf> = None;
    let mut cur: Option<&Path> = Some(start.as_path());
    while let Some(dir) = cur {
        if dir.join("monster.toml").is_file() {
            project_root = Some(dir.to_path_buf());
            break;
        }
        if fallback_deps_root.is_none() && dir.join(".monster").join("deps").is_dir() {
            fallback_deps_root = Some(dir.to_path_buf());
        }
        cur = dir.parent();
    }

    let Some(root) = project_root.or(fallback_deps_root) else {
        return Vec::new();
    };

    let mut result = Vec::new();
    for lib in parse_build_libs_from_manifest(&root.join("monster.toml")) {
        if is_safe_lib_name(&lib) && !result.contains(&lib) {
            result.push(lib);
        }
    }

    let deps_dir = root.join(".monster").join("deps");
    if deps_dir.is_dir() {
        if let Ok(entries) = fs::read_dir(&deps_dir) {
            let mut dep_manifests: Vec<PathBuf> = entries
                .filter_map(|e| e.ok())
                .map(|e| e.path().join("monster.toml"))
                .filter(|p| p.is_file())
                .collect();
            dep_manifests.sort();
            for manifest_path in dep_manifests {
                for lib in parse_build_libs_from_manifest(&manifest_path) {
                    if is_safe_lib_name(&lib) && !result.contains(&lib) {
                        result.push(lib);
                    }
                }
            }
        }
    }

    result
}

// Keep env imported cleanly only if needed, or remove unused import warning.
#[allow(dead_code)]
fn _current_dir_fallback() -> PathBuf {
    env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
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
        let dir = env::temp_dir().join(format!("monster_pkg_test_{}_{}_{}", label, id, stamp));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn new_project_creates_expected_files_and_rejects_existing() {
        let base = temp_dir("new");
        let created = new_project_at(&base, "demo_app").expect("should create project");
        assert!(created.join("monster.toml").is_file());
        assert!(created.join("src").join("main.mon").is_file());
        assert!(created.join(".gitignore").is_file());

        let manifest = module::load_manifest(&created).expect("manifest should parse");
        assert_eq!(manifest.name, "demo_app");
        assert_eq!(manifest.version, "0.1.0");
        assert_eq!(manifest.entry, "src/main.mon");

        let err = new_project_at(&base, "demo_app").unwrap_err();
        assert!(err.contains("already exists"), "unexpected error: {}", err);

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn new_project_rejects_invalid_names() {
        let base = temp_dir("new_invalid");
        assert!(new_project_at(&base, "").is_err());
        assert!(new_project_at(&base, "../escape").is_err());
        assert!(new_project_at(&base, "a/b").is_err());
        assert!(new_project_at(&base, "-flag").is_err());
        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn init_project_creates_missing_files_idempotently() {
        let dir = temp_dir("init");
        let first = init_project_at(&dir).expect("init should succeed");
        assert_eq!(first, vec!["monster.toml", "src/main.mon"]);

        // Second init should be a no-op and not overwrite existing main.mon
        fs::write(dir.join("src").join("main.mon"), "// custom\n").unwrap();
        let second = init_project_at(&dir).expect("second init should succeed");
        assert!(second.is_empty());
        assert_eq!(
            fs::read_to_string(dir.join("src").join("main.mon")).unwrap(),
            "// custom\n"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn add_and_install_local_dependency_updates_manifest_deps_and_lock() {
        let base = temp_dir("add_local");
        let app_dir = new_project_at(&base, "my_app").unwrap();

        let lib_dir = base.join("libs").join("jsonx");
        fs::create_dir_all(lib_dir.join("src")).unwrap();
        fs::write(
            lib_dir.join("src").join("lib.mon"),
            "pub fn version() -> Int { 3 }\n",
        )
        .unwrap();
        fs::write(lib_dir.join("sub.mon"), "pub fn sub_val() -> Int { 7 }\n").unwrap();

        let (pkg_name, stored) =
            add_dependency_at(&app_dir, "../libs/jsonx").expect("add local dep should succeed");
        assert_eq!(pkg_name, "jsonx");
        assert_eq!(stored, "../libs/jsonx");

        // Manifest remains valid for module::load_manifest
        let manifest = module::load_manifest(&app_dir).expect("manifest still parses");
        assert_eq!(manifest.name, "my_app");

        let deps_map = parse_dependencies_from_manifest(&app_dir.join("monster.toml")).unwrap();
        assert_eq!(deps_map.get("jsonx").map(String::as_str), Some("../libs/jsonx"));

        // Installed in .monster/deps/jsonx
        assert!(app_dir
            .join(".monster/deps/jsonx/src/lib.mon")
            .is_file());
        assert!(app_dir.join("monster.lock").is_file());
        let lock_txt = fs::read_to_string(app_dir.join("monster.lock")).unwrap();
        assert!(lock_txt.contains("name = \"jsonx\""));
        assert!(lock_txt.contains("kind = \"path\""));

        // Remove .monster/deps and test install_dependencies_at restores it
        fs::remove_dir_all(app_dir.join(".monster/deps")).unwrap();
        let installed = install_dependencies_at(&app_dir).expect("install should restore");
        assert_eq!(installed, vec![("jsonx".to_string(), true)]);
        assert!(app_dir
            .join(".monster/deps/jsonx/src/lib.mon")
            .is_file());

        // Second install sees it already present
        let cached = install_dependencies_at(&app_dir).expect("cached install");
        assert_eq!(cached, vec![("jsonx".to_string(), false)]);

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn resolve_package_import_walks_upward_and_supports_entries_and_subpaths() {
        let base = temp_dir("resolve_pkg");
        let project = base.join("workspace");
        let nested_src = project.join("src").join("nested");
        fs::create_dir_all(&nested_src).unwrap();

        // Package 1: src/lib.mon + sub.mon
        let p1 = project.join(".monster/deps/jsonx");
        fs::create_dir_all(p1.join("src")).unwrap();
        fs::write(p1.join("src/lib.mon"), "pub fn a() -> Int { 1 }\n").unwrap();
        fs::write(p1.join("sub.mon"), "pub fn b() -> Int { 2 }\n").unwrap();

        // Package 2: root lib.mon
        let p2 = project.join(".monster/deps/rootlib");
        fs::create_dir_all(&p2).unwrap();
        fs::write(p2.join("lib.mon"), "pub fn c() -> Int { 3 }\n").unwrap();

        // Package 3: custom monster.toml entry
        let p3 = project.join(".monster/deps/custom");
        fs::create_dir_all(p3.join("mod")).unwrap();
        fs::write(
            p3.join("monster.toml"),
            "name = \"custom\"\nversion = \"0.1.0\"\nentry = \"mod/entry.mon\"\n",
        )
        .unwrap();
        fs::write(p3.join("mod/entry.mon"), "pub fn d() -> Int { 4 }\n").unwrap();

        assert_eq!(
            resolve_package_import("jsonx", &nested_src),
            Some(fs::canonicalize(p1.join("src/lib.mon")).unwrap())
        );
        assert_eq!(
            resolve_package_import("jsonx/sub.mon", &nested_src),
            Some(fs::canonicalize(p1.join("sub.mon")).unwrap())
        );
        assert_eq!(
            resolve_package_import("rootlib", &nested_src),
            Some(fs::canonicalize(p2.join("lib.mon")).unwrap())
        );
        assert_eq!(
            resolve_package_import("custom", &nested_src),
            Some(fs::canonicalize(p3.join("mod/entry.mon")).unwrap())
        );

        // Relative or unknown imports return None
        assert_eq!(resolve_package_import("./local.mon", &nested_src), None);
        assert_eq!(resolve_package_import("nonexistent", &nested_src), None);

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn classify_spec_handles_local_and_github_slugs_and_urls() {
        let base = temp_dir("classify");
        let (name1, src1) = classify_spec(&base, "atpaawej/jsonx").unwrap();
        assert_eq!(name1, "jsonx");
        assert_eq!(
            src1,
            DepSource::Git("https://github.com/atpaawej/jsonx".to_string())
        );

        let (name2, src2) =
            classify_spec(&base, "https://github.com/atpaawej/monster-http.git").unwrap();
        assert_eq!(name2, "monster-http");
        assert_eq!(
            src2,
            DepSource::Git("https://github.com/atpaawej/monster-http.git".to_string())
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn collect_build_libs_reads_root_and_dep_manifests() {
        let base = temp_dir("build_libs");
        let project = base.join("app");
        let nested_src = project.join("src").join("nested");
        fs::create_dir_all(&nested_src).unwrap();

        fs::write(
            project.join("monster.toml"),
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"src/main.mon\"\n\n[build]\nlibs = [\"openblas\", \"m\", \"invalid;lib\", \"\"]\n",
        )
        .unwrap();

        let dep_a = project.join(".monster/deps/linalg");
        fs::create_dir_all(&dep_a).unwrap();
        fs::write(
            dep_a.join("monster.toml"),
            "[package]\nname = \"linalg\"\nversion = \"0.1.0\"\nentry = \"src/lib.mon\"\n\n[build]\nlibs = [\n  \"m\",\n  \"stdc++\",\n  \"-bad\",\n]\n",
        )
        .unwrap();

        let dep_b = project.join(".monster/deps/zwrap");
        fs::create_dir_all(&dep_b).unwrap();
        fs::write(
            dep_b.join("monster.toml"),
            "[package]\nname = \"zwrap\"\nversion = \"0.1.0\"\nentry = \"src/lib.mon\"\n\n[build]\nlibs = [\"z\", \"openblas\"]\n",
        )
        .unwrap();

        let entry = nested_src.join("main.mon");
        let libs = collect_build_libs(&entry);
        assert_eq!(libs, vec!["openblas", "m", "stdc++", "z"]);

        let _ = fs::remove_dir_all(&base);
    }
}
