use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

const UPGRADE_INSTALL_URL: &str =
    "https://raw.githubusercontent.com/atpaawej/monster/main/install.sh";

/// Detect an available C compiler (`cc`, `gcc`, or `clang`) by checking `--version`.
pub fn detect_cc() -> Option<&'static str> {
    for candidate in ["cc", "gcc", "clang"] {
        if let Ok(status) = Command::new(candidate)
            .arg("--version")
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
        {
            if status.success() {
                return Some(candidate);
            }
        }
    }
    None
}

fn pkg_config_exists(lib: &str) -> bool {
    Command::new("pkg-config")
        .arg("--exists")
        .arg(lib)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

fn check_sqlite3() -> (bool, &'static str) {
    if Path::new("/usr/include/sqlite3.h").exists() {
        return (true, "/usr/include/sqlite3.h");
    }
    if Path::new("/usr/local/include/sqlite3.h").exists() {
        return (true, "/usr/local/include/sqlite3.h");
    }
    if pkg_config_exists("sqlite3") {
        return (true, "pkg-config sqlite3");
    }
    (false, "not found")
}

fn check_openssl() -> (bool, &'static str) {
    if Path::new("/usr/include/openssl/ssl.h").exists() {
        return (true, "/usr/include/openssl/ssl.h");
    }
    if Path::new("/usr/local/include/openssl/ssl.h").exists() {
        return (true, "/usr/local/include/openssl/ssl.h");
    }
    if pkg_config_exists("openssl") {
        return (true, "pkg-config openssl");
    }
    (false, "not found")
}

fn run_c11_pthread_sanity(cc: &str) -> Result<(), String> {
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp = env::temp_dir();
    let c_path = tmp.join(format!("monster_doctor_{}_{}.c", process::id(), stamp));
    let bin_path = tmp.join(format!("monster_doctor_{}_{}", process::id(), stamp));

    let c_src = r#"#include <pthread.h>
#include <stddef.h>

static void* mn_doctor_worker(void* arg) {
    int* out = (int*)arg;
    *out = 42;
    return NULL;
}

int main(void) {
    pthread_t th;
    int val = 0;
    if (pthread_create(&th, NULL, mn_doctor_worker, &val) != 0) {
        return 1;
    }
    if (pthread_join(th, NULL) != 0) {
        return 1;
    }
    return (val == 42) ? 0 : 1;
}
"#;

    fs::write(&c_path, c_src)
        .map_err(|e| format!("failed to write temp C test: {}", e))?;

    let compile_out = Command::new(cc)
        .arg("-std=c11")
        .arg("-pthread")
        .arg("-O2")
        .arg("-o")
        .arg(&bin_path)
        .arg(&c_path)
        .output();

    let _ = fs::remove_file(&c_path);

    let compile_out = match compile_out {
        Ok(o) => o,
        Err(e) => {
            let _ = fs::remove_file(&bin_path);
            return Err(format!("failed to invoke `{}`: {}", cc, e));
        }
    };
    if !compile_out.status.success() {
        let _ = fs::remove_file(&bin_path);
        let stderr = String::from_utf8_lossy(&compile_out.stderr);
        return Err(format!(
            "`{}` failed to compile C11 + pthread test: {}",
            cc,
            stderr.trim()
        ));
    }

    let run_res = Command::new(&bin_path).status();
    let _ = fs::remove_file(&bin_path);

    match run_res {
        Ok(s) if s.success() => Ok(()),
        Ok(s) => Err(format!("sanity binary exited with status {:?}", s.code())),
        Err(e) => Err(format!("failed to run sanity binary: {}", e)),
    }
}

fn check_path_status() -> (bool, bool) {
    let home_bin = env::var_os("HOME").map(|h| PathBuf::from(h).join(".monster").join("bin"));
    let home_bin_canon = home_bin
        .as_ref()
        .and_then(|p| fs::canonicalize(p).ok())
        .or(home_bin);

    let mut monster_on_path = false;
    let mut monster_bin_dir_on_path = false;

    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            if dir.join("monster").is_file() {
                monster_on_path = true;
            }
            if let Some(ref hb) = home_bin_canon {
                let dir_canon = fs::canonicalize(&dir).unwrap_or(dir);
                if &dir_canon == hb {
                    monster_bin_dir_on_path = true;
                }
            }
        }
    }

    (monster_on_path, monster_bin_dir_on_path)
}

/// Check C compiler, pthread, SQLite3/OpenSSL headers, PATH, and run a C11 + pthread sanity test.
/// Returns `0` if the core C compiler works, `1` if missing or broken.
pub fn cmd_doctor() -> i32 {
    println!("Monster Toolchain Doctor");
    println!("========================");

    let cc = detect_cc();
    let mut core_ok = false;

    match cc {
        Some(compiler) => {
            println!("[ok]   C compiler: {}", compiler);
            match run_c11_pthread_sanity(compiler) {
                Ok(()) => {
                    println!("[ok]   C11 + pthread: compile & run passed");
                    core_ok = true;
                }
                Err(err) => {
                    println!("[FAIL] C11 + pthread: {}", err);
                }
            }
        }
        None => {
            println!("[FAIL] C compiler: none of cc, gcc, clang found on PATH");
            println!("       Install gcc or clang to compile Monster programs.");
        }
    }

    let (sqlite_ok, sqlite_detail) = check_sqlite3();
    if sqlite_ok {
        println!("[ok]   SQLite3: {}", sqlite_detail);
    } else {
        println!(
            "[warn] SQLite3: not found (optional; needed for `Db` — install libsqlite3-dev)"
        );
    }

    let (ssl_ok, ssl_detail) = check_openssl();
    if ssl_ok {
        println!("[ok]   OpenSSL: {}", ssl_detail);
    } else {
        println!(
            "[warn] OpenSSL: not found (optional; needed for HTTPS `Net` — install libssl-dev)"
        );
    }

    let (monster_on_path, home_bin_on_path) = check_path_status();
    if monster_on_path || home_bin_on_path {
        if monster_on_path && home_bin_on_path {
            println!("[ok]   PATH: `monster` and `~/.monster/bin` are on PATH");
        } else if monster_on_path {
            println!("[ok]   PATH: `monster` is on PATH");
        } else {
            println!("[ok]   PATH: `~/.monster/bin` is on PATH");
        }
    } else {
        println!("[warn] PATH: `monster` / `~/.monster/bin` not found on PATH");
        println!("       Add: export PATH=\"$HOME/.monster/bin:$PATH\"");
    }

    println!();
    if core_ok {
        println!("Summary: ready to compile and run Monster programs.");
        0
    } else {
        println!("Summary: missing or non-functional C11 compiler.");
        1
    }
}

pub(crate) fn uninstall_in(home_dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut removed = Vec::new();
    let monster_dir = home_dir.join(".monster");
    let local_bin_monster = home_dir.join(".local").join("bin").join("monster");

    if let Ok(meta) = fs::symlink_metadata(&local_bin_monster) {
        if meta.file_type().is_symlink() {
            let link_target = fs::read_link(&local_bin_monster).map_err(|e| {
                format!(
                    "failed to read symlink `{}`: {}",
                    local_bin_monster.display(),
                    e
                )
            })?;
            let resolved_target = if link_target.is_absolute() {
                link_target
            } else {
                local_bin_monster
                    .parent()
                    .unwrap_or(home_dir)
                    .join(link_target)
            };
            let monster_canon =
                fs::canonicalize(&monster_dir).unwrap_or_else(|_| monster_dir.clone());
            let target_canon =
                fs::canonicalize(&resolved_target).unwrap_or(resolved_target.clone());
            if resolved_target.starts_with(&monster_dir) || target_canon.starts_with(&monster_canon)
            {
                fs::remove_file(&local_bin_monster).map_err(|e| {
                    format!(
                        "failed to remove symlink `{}`: {}",
                        local_bin_monster.display(),
                        e
                    )
                })?;
                removed.push(local_bin_monster);
            }
        }
    }

    if let Ok(meta) = fs::symlink_metadata(&monster_dir) {
        if meta.file_type().is_dir() {
            fs::remove_dir_all(&monster_dir).map_err(|e| {
                format!("failed to remove `{}`: {}", monster_dir.display(), e)
            })?;
        } else {
            fs::remove_file(&monster_dir).map_err(|e| {
                format!("failed to remove `{}`: {}", monster_dir.display(), e)
            })?;
        }
        removed.push(monster_dir);
    }

    Ok(removed)
}

/// Remove `~/.monster` and `~/.local/bin/monster` symlink if it points into `~/.monster`.
pub fn cmd_uninstall() -> i32 {
    let Some(home) = env::var_os("HOME") else {
        eprintln!("error: HOME environment variable is not set");
        return 1;
    };
    let home_dir = PathBuf::from(home);
    match uninstall_in(&home_dir) {
        Ok(removed) => {
            if removed.is_empty() {
                println!("Monster is not installed in `{}`.", home_dir.display());
            } else {
                for path in removed {
                    println!("removed: {}", path.display());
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

fn download_text(url: &str) -> Result<String, String> {
    if let Ok(out) = Command::new("curl").args(["-fsSL", url]).output() {
        if out.status.success() {
            let text = String::from_utf8_lossy(&out.stdout).to_string();
            if !text.trim().is_empty() {
                return Ok(text);
            }
        }
    }

    if let Ok(out) = Command::new("wget").args(["-qO-", url]).output() {
        if out.status.success() {
            let text = String::from_utf8_lossy(&out.stdout).to_string();
            if !text.trim().is_empty() {
                return Ok(text);
            }
        }
    }

    Err(format!(
        "failed to download `{}` (repository may be private, offline, or curl/wget is unavailable)",
        url
    ))
}

/// Download and run `install.sh` from GitHub, or print a clear message if unreachable/private.
pub fn cmd_upgrade() -> i32 {
    println!("Checking for Monster updates from {}...", UPGRADE_INSTALL_URL);
    let script = match download_text(UPGRADE_INSTALL_URL) {
        Ok(s) => s,
        Err(err) => {
            eprintln!("upgrade unavailable: {}", err);
            eprintln!("If building from a local checkout, run: sh install.sh --local");
            return 1;
        }
    };

    if !script.starts_with("#!") {
        eprintln!("upgrade aborted: downloaded content does not appear to be an installer script");
        return 1;
    }

    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let script_path =
        env::temp_dir().join(format!("monster_upgrade_{}_{}.sh", process::id(), stamp));
    if let Err(e) = fs::write(&script_path, script) {
        eprintln!("error: failed to write temporary installer script: {}", e);
        return 1;
    }

    let status = Command::new("sh").arg(&script_path).status();
    let _ = fs::remove_file(&script_path);

    match status {
        Ok(s) => s.code().unwrap_or(1),
        Err(e) => {
            eprintln!("error: failed to run installer script: {}", e);
            1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static TEST_COUNTER: AtomicUsize = AtomicUsize::new(0);

    fn temp_dir(label: &str) -> PathBuf {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = env::temp_dir().join(format!("monster_doc_test_{}_{}_{}", label, id, stamp));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn detect_cc_finds_compiler_in_standard_env() {
        // On a Rust/C build machine, cc/gcc/clang should be detectable.
        let cc = detect_cc();
        assert!(cc.is_some(), "expected at least one of cc/gcc/clang");
        let name = cc.unwrap();
        assert!(matches!(name, "cc" | "gcc" | "clang"));
    }

    #[test]
    fn c11_pthread_sanity_passes() {
        let cc = detect_cc().expect("C compiler required for test");
        run_c11_pthread_sanity(cc).expect("C11 + pthread sanity test should pass");
    }

    #[test]
    fn cmd_doctor_returns_zero_when_cc_available() {
        assert_eq!(cmd_doctor(), 0);
    }

    #[cfg(unix)]
    #[test]
    fn uninstall_removes_monster_dir_and_matching_symlink_only() {
        use std::os::unix::fs::symlink;

        let home = temp_dir("uninstall");
        let monster_bin = home.join(".monster").join("bin");
        let local_bin = home.join(".local").join("bin");
        fs::create_dir_all(&monster_bin).unwrap();
        fs::create_dir_all(&local_bin).unwrap();

        let bin_file = monster_bin.join("monster");
        fs::write(&bin_file, "#!/bin/sh\n").unwrap();
        let sym = local_bin.join("monster");
        symlink(&bin_file, &sym).unwrap();

        let removed = uninstall_in(&home).expect("uninstall should succeed");
        assert_eq!(removed.len(), 2);
        assert!(!home.join(".monster").exists());
        assert!(fs::symlink_metadata(&sym).is_err());

        // Now verify an unrelated symlink in ~/.local/bin/monster is NOT removed
        let other_target = home.join("other_monster");
        fs::write(&other_target, "x").unwrap();
        symlink(&other_target, &sym).unwrap();
        let removed2 = uninstall_in(&home).expect("second uninstall should succeed");
        assert!(removed2.is_empty());
        assert!(fs::symlink_metadata(&sym).is_ok());

        let _ = fs::remove_dir_all(&home);
    }
}
