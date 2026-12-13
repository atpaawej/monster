use std::process::Command;

fn monster_bin() -> &'static str {
    env!("CARGO_BIN_EXE_monster")
}

#[test]
fn e2e_run_and_test_hello() {
    let run_out = Command::new(monster_bin())
        .args(["run", "examples/hello.mon"])
        .output()
        .expect("run monster");
    assert!(
        run_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout).trim(),
        "Hello from Monster, World"
    );

    let test_out = Command::new(monster_bin())
        .args(["test", "examples/hello.mon"])
        .output()
        .expect("test monster");
    assert!(test_out.status.success());
    assert!(String::from_utf8_lossy(&test_out.stdout).contains("[PASS] greet pure function"));
}

#[test]
fn e2e_run_and_test_billing() {
    let run_out = Command::new(monster_bin())
        .args(["run", "examples/billing.mon"])
        .output()
        .expect("run billing");
    assert!(
        run_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    assert!(stdout.contains("Charged user: usr_42"));
    assert!(stdout.contains("Receipt at 1700000000000"));

    let test_out = Command::new(monster_bin())
        .args(["test", "examples/billing.mon"])
        .output()
        .expect("test billing");
    assert!(
        test_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&test_out.stderr)
    );
    let t_stdout = String::from_utf8_lossy(&test_out.stdout);
    assert!(t_stdout.contains("[PASS] deterministic billing with mocked capabilities"));
    assert!(t_stdout.contains("[PASS] list value semantics prevent accidental aliasing"));
}

#[test]
fn e2e_agent_guardrails_json_diagnostics() {
    let out = Command::new(monster_bin())
        .args(["check", "--json", "examples/agent_guardrails.mon"])
        .output()
        .expect("check agent_guardrails");
    assert!(!out.status.success());
    let json = String::from_utf8_lossy(&out.stdout);
    assert!(json.contains("\"ok\": false"));
    for code in ["E0401", "E0303", "E0205", "E0302", "E0204", "E0201"] {
        assert!(json.contains(code), "missing {} in json:\n{}", code, json);
    }
}

#[test]
fn e2e_ctx_and_fmt_check() {
    let fmt_out = Command::new(monster_bin())
        .args(["fmt", "--check", "examples/billing.mon"])
        .output()
        .expect("fmt --check");
    assert!(fmt_out.status.success());

    let ctx_out = Command::new(monster_bin())
        .args(["ctx", "examples/billing.mon"])
        .output()
        .expect("ctx");
    assert!(ctx_out.status.success());
    let ctx = String::from_utf8_lossy(&ctx_out.stdout);
    assert!(ctx.contains("fn charge_account(user: UserId, balance: Cents, cost: Cents) -> Receipt ! BillingErr uses (Clock, Io)"));
}

#[test]
fn e2e_v02_showcase_multifile() {
    let run_out = Command::new(monster_bin())
        .args(["run", "examples/v02_showcase/main.mon"])
        .output()
        .expect("run v02 showcase");
    assert!(
        run_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    assert!(stdout.contains("Trait dispatch: auth-api:8080 [UP]"));
    assert!(stdout.contains("After mut self: auth-api:8080 [DOWN]"));
    assert!(stdout.contains("JSON decoded:   auth-api:8080 [DOWN]"));
    assert!(stdout.contains("Map lookup auth-api=8080"));
    assert!(stdout.contains("Parallel scope tasks: 6 + 6"));

    let test_out = Command::new(monster_bin())
        .args(["test", "examples/v02_showcase/main.mon"])
        .output()
        .expect("test v02 showcase");
    assert!(
        test_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&test_out.stderr)
    );
    assert!(String::from_utf8_lossy(&test_out.stdout).contains("[PASS] v02 showcase end-to-end"));
}

#[test]
fn e2e_v03_closures_sqlite_http_and_cli_tooling() {
    let run_out = Command::new(monster_bin())
        .args(["run", "examples/v03_web_sqlite.mon"])
        .output()
        .expect("run v03_web_sqlite");
    assert!(
        run_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    assert!(stdout.contains("Closures map/filter: [20,40,60]"));
    assert!(stdout.contains("SQLite pending tasks: [\"Ship installer\"]"));
    assert!(stdout.contains("HTTP GET /health -> {\"status\":\"ok\"}"));
    assert!(stdout.contains("HTTP GET /tasks  -> [\"Ship installer\"]"));

    let test_out = Command::new(monster_bin())
        .args(["test", "examples/v03_web_sqlite.mon"])
        .output()
        .expect("test v03_web_sqlite");
    assert!(
        test_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&test_out.stderr)
    );
    assert!(String::from_utf8_lossy(&test_out.stdout).contains("[PASS] v03 closures sqlite and http"));

    let doc_out = Command::new(monster_bin())
        .arg("doctor")
        .output()
        .expect("monster doctor");
    assert!(doc_out.status.success());
    assert!(String::from_utf8_lossy(&doc_out.stdout).contains("Summary: ready to compile and run Monster programs."));
}

#[test]
fn e2e_v04_features() {
    let run_out = Command::new(monster_bin())
        .args(["run", "examples/v04_features.mon"])
        .output()
        .expect("run v04_features");
    assert!(
        run_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    assert!(stdout.contains("Grid: g[0,1]=9 neg[0,1]=-9"), "stdout:\n{}", stdout);
    assert!(stdout.contains("Str: lower=monster ch=H"), "stdout:\n{}", stdout);
    assert!(stdout.contains("List slice: [99,30]"), "stdout:\n{}", stdout);
    assert!(stdout.contains("CSV rows=2 has_quote=true"), "stdout:\n{}", stdout);
    assert!(stdout.contains("Epoch UTC: 1970-01-01"), "stdout:\n{}", stdout);
    assert!(stdout.contains("Regex: id=# ok=#"), "stdout:\n{}", stdout);
    assert!(stdout.contains("Zlib: monster-zlib-payload-monster-zlib-payload"), "stdout:\n{}", stdout);
    assert!(stdout.contains("Process: hello-proc"), "stdout:\n{}", stdout);
    assert!(stdout.contains("TCP: echo:ping"), "stdout:\n{}", stdout);

    let test_out = Command::new(monster_bin())
        .args(["test", "examples/v04_features.mon"])
        .output()
        .expect("test v04_features");
    assert!(
        test_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&test_out.stderr)
    );
    assert!(String::from_utf8_lossy(&test_out.stdout).contains("[PASS] v04 language and stdlib features"));
}
