# Monster Programming Language Specification (v0.1)

**Monster** (`.mon`) is a compiled, memory-safe, AI-agent-native programming language designed to combine **C/Rust-tier native performance**, **Python-level clarity**, and **compiler-enforced reliability guardrails** so AI coding agents cannot silently introduce bugs.

---

## 1. Design Philosophy & Agent-Native Guarantees

Monster eliminates entire classes of LLM and human coding mistakes at compile time:

1. **Zero Escape Hatches:** No `any`, no `null`/`undefined`, no `unsafe`, no unchecked casts, no exceptions (`throw`/`try-catch`), no variable shadowing, no implicit type coercions (`Int` never implicitly converts to `Float`).
2. **One Canonical Way:** Clean braces `{}` without semicolons, one loop family (`for`/`while`/`loop`), one error model (`!` / `?` / `catch`), one formatting style (`monster fmt`), zero inheritance.
3. **Value Semantics (No GC, No `'a` Lifetimes):** Data behaves as independent owned values. No shared mutable aliasing across variables, no data races, no garbage collector pauses, and no Rust lifetime annotations.
4. **Typed Errors + Explicit Capabilities (Zero-Cost Effect System):** Every function signature declares what errors it can fail with (`! Err`) and what system capabilities it requires (`uses (Io, Clock, Env, Rand, Net)`). Pure functions cannot call effectful functions.
5. **First-Class Branded & Refinement Types:** `distinct` prevents mixing domain IDs (`UserId` vs `OrderId`). `where` refinements validate ranges/lengths at compile time for literals and require explicit `.parse()` at runtime boundaries.
6. **Exhaustive & Bounds-Safe by Construction:** `match` must cover every variant. `List[T]` indexing (`list[i]` / `list.get(i)`) returns `Option[T]`. Division `/` requires a non-zero literal or `NonZero` refined type (otherwise use `Int.div(a, b) -> Option[Int]`).
7. **Machine-Readable Diagnostics:** `monster check --json` emits structured errors with error codes, spans, violated rules, and exact repair hints.

---

## 2. Lexical Structure

- **File extension:** `.mon`
- **Comments:** `// line comment` and `/* block comment */`
- **Identifiers:** `[a-zA-Z_][a-zA-Z0-9_]*`
- **Literals:**
  - `Int`: `42`, `1_000`, `-7` (`int64_t`)
  - `Float`: `3.14`, `-0.5` (`double`)
  - `Bool`: `true`, `false`
  - `Str`: `"hello\n"` (UTF-8 immutable value string)
- **Keywords:**
  `fn`, `let`, `mut`, `type`, `distinct`, `where`, `struct`, `enum`, `error`,
  `if`, `else`, `match`, `for`, `in`, `while`, `loop`, `break`, `continue`,
  `return`, `fail`, `catch`, `uses`, `with`, `test`, `requires`, `ensures`,
  `true`, `false`, `and`, `or`, `not`, `as`, `import`

---

## 3. Type System

### 3.1 Built-in Types
- `Int` (64-bit signed integer)
- `Float` (64-bit IEEE-754 float)
- `Bool` (`true` | `false`)
- `Str` (length-tracked UTF-8 string value)
- `Unit` (`()` — empty return value; functions omitting `->` return `Unit`)
- `List[T]` (growable value list)
- `Option[T]` (`Some(value: T)` | `None`)
- `Result[T, E]` (`Ok(value: T)` | `Err(err: E)`)

### 3.2 Branded & Refined Types (`distinct` / `where`)
```rust
type UserId = distinct Str where len > 0
type Port = distinct Int where 1..65535
type NonZero = distinct Int where it != 0
type Percent = distinct Int where 0..100
```

**Construction rules (Anti-Mistake Guarantee):**
- **Compile-time literal verification:** `Port(8080)` checks `1 <= 8080 <= 65535` during compilation and compiles to zero-cost `int64_t`. `Port(70000)` is a compile error (`E0301`).
- **Runtime boundary parsing:** Calling `Port(x)` on a runtime `Int` variable `x` is a **compile error** (`E0302`). You must call `Port.parse(x) -> Result[Port, RefineErr]` (or `Port.parse(x) -> Port ! RefineErr` with `?`/`catch`) so invalid inputs are handled explicitly.
- **Zero-cost unwrap:** `.value` extracts the underlying base value (`port.value` has type `Int`).
- **Distinctness:** `UserId` and `Str` (or `OrderId`) cannot be compared or assigned without explicit wrapping/unwrapping.

### 3.3 Structs & Enums (Algebraic Data Types)
```rust
struct User {
    id: UserId
    name: Str
    age: Int
}

enum Status {
    Active
    Suspended(reason: Str)
    Deleted(at_epoch: Int)
}
```
Structs and enums have **value semantics**. Passing a struct to a function does not allow hidden mutation of the caller's binding.

### 3.4 Error Declarations
```rust
error AppErr {
    NotFound(key: Str)
    InvalidPort(raw: Int)
    DivisionByZero
}
```

---

## 4. Functions, Contracts, Errors & Capabilities

### 4.1 Function Signature
```rust
fn name(param1: Type1, param2: Type2) -> ReturnType ! ErrorType uses (Cap1, Cap2)
    requires <bool_expr>
    ensures <bool_expr>
{
    ...
}
```
- `-> ReturnType` defaults to `Unit` if omitted.
- `! ErrorType` is omitted if the function cannot fail.
- `uses (...)` is omitted if the function is pure (uses no capabilities).
- `requires` / `ensures` are optional pre/post-conditions checked at runtime in `debug`/`test` builds (with `result` bound to the return value in `ensures`).

### 4.2 Capabilities
Built-in capabilities in v0.1:
- `Io`: `Io.println(s)`, `Io.print(s)`, `Io.eprintln(s)`
- `Clock`: `Clock.now_ms() -> Int`
- `Env`: `Env.get(key: Str) -> Option[Str]`
- `Rand`: `Rand.int(min: Int, max: Int) -> Int`

**Capability Scoping (`with`):**
Tests and orchestrators can deterministically override capabilities in a lexical block:
```rust
with Clock.fixed(1700000000000) {
    let ts = Clock.now_ms()
    assert_eq(ts, 1700000000000)
}
```
Inside `with Clock.fixed(...)`, the `Clock` capability is satisfied locally without propagating `Clock` upward if all other code in the block is pure!

### 4.3 Error Propagation & Handling
- `fail AppErr.NotFound("k")` exits the current function with an error (only valid when return signature has `! AppErr`).
- `expr?` unwraps a fallible expression `T ! E` (or `Result[T, E]`), propagating `E` if the enclosing function declares `! E`.
- `expr catch e { ... }` handles an error inline and evaluates to `T`.

---

## 5. Statements & Expressions

- **Bindings:** `let x = 1` (immutable), `let mut count = 0` (mutable local). **Variable shadowing in the same function is a compile error (`E0201`).**
- **Conditionals:** `if cond { ... } else { ... }` (brackets required, parens around `cond` forbidden/unnecessary).
- **Pattern Matching:**
  ```rust
  match status {
      Status.Active => Io.println("ok")
      Status.Suspended(reason) => Io.println(reason)
      Status.Deleted(ts) => Io.println(Int.to_str(ts))
  }
  ```
  `match` MUST be exhaustive over `enum`, `Option[T]`, `Result[T, E]`, and `Bool`. Missing variants trigger `E0205` listing the exact unhandled patterns.
- **Loops:**
  - `for item in list { ... }`
  - `for i in 0..10 { ... }` (`0..10` exclusive, `0..=10` inclusive)
  - `while cond { ... }`
  - `loop { ... }`
- **Safe Indexing & Arithmetic:**
  - `list[i]` and `list.get(i)` return `Option[T]`.
  - `a / b` is permitted when `b` is a non-zero literal or a `NonZero` refined type; otherwise `Int.div(a, b) -> Option[Int]` must be used.

---

## 6. Inline Tests

```rust
test "port validation" {
    let ok_port = Port(8080)
    assert_eq(ok_port.value, 8080)

    match Port.parse(99999) {
        Result.Ok(_) => assert(false)
        Result.Err(_) => assert(true)
    }
}
```
Tests run deterministically via `monster test <file.mon>`.

---

## 7. Compiler CLI & JSON Diagnostics

### Commands
- `monster check <file.mon> [--json]` — Parse + type/effect/refinement check in milliseconds.
- `monster build <file.mon> [-o <bin>]` — Emit C11 and compile native binary with `gcc -O2`.
- `monster run <file.mon>` — Compile to temporary binary and run `main()`.
- `monster test <file.mon>` — Compile and run all `test` blocks.
- `monster fmt <file.mon> [--check]` — Format to canonical style.
- `monster ctx <file.mon>` — Emit token-compact API/contract summary for AI agents.

### JSON Diagnostic Schema (`--json`)
```json
{
  "ok": false,
  "file": "app.mon",
  "diagnostics": [
    {
      "code": "E0401",
      "severity": "error",
      "rule": "capability-required",
      "line": 12,
      "col": 5,
      "end_line": 12,
      "end_col": 22,
      "message": "function `pure_calc` uses capability `Io` without declaring `uses (Io)`",
      "hint": "add `uses (Io)` to `pure_calc` signature or remove the `Io` call",
      "fix": "fn pure_calc(...) -> Int uses (Io)"
    }
  ]
}
```

---

## 8. C11 Lowering Contract (v0.1 Backend)

- `Int` -> `int64_t`
- `Float` -> `double`
- `Bool` -> `bool`
- `Str` -> `MnStr { const char* data; int64_t len; }`
- `distinct T` -> underlying C type (zero runtime overhead)
- `Option[T]` / `Result[T, E]` / `T ! E` / `enum` -> tagged C structs (`struct { uint8_t tag; union { ... } payload; }`)
- `List[T]` -> value-semantic dynamic array (`MnList_T`) cloned on copy when needed and freed on scope exit
- Capabilities (`Io`, `Clock`, `Env`, `Rand`) -> `MnCtx*` context pointer passed implicitly to functions declaring `uses (...)`, allowing `with Cap.fixed(...)` overrides on the stack.

---

## 9. v0.2 Production Extensions

### 9.1 Modules, Visibility & `monster.toml`
- `pub` marks `fn`, `struct`, `enum`, `error`, `type`, or `trait` items as exported across module boundaries.
- `import "rel/path.mon"` or `import "rel/path.mon" as alias` loads another `.mon` file relative to the importing file (detecting cyclic `E0501`, missing `E0502`, and private access `E0503`).
- `monster.toml` supports `name`, `version`, and `entry` for multi-file projects (`monster check` / `monster build` / `monster run` without arguments uses `entry`).

### 9.2 Value-Oriented OOP (`impl` + `trait`, Zero Inheritance)
- `impl TypeName { fn method(self, ...) -> Ret { ... } }` adds methods with value semantics (`self` borrows; `mut self` mutates the receiver binding).
- `trait TraitName { fn method(self, ...) -> Ret }` defines static-dispatch interfaces.
- `impl TraitName for TypeName { ... }` verifies all trait methods match signatures.

### 9.3 Generics, `Map[K, V]`, `Set[T]`, `Int32`, `Byte`
- Generic structs and functions use `[T]` or `[T: TraitBound]` (monomorphized cleanly to C11).
- `Map[K, V]`: `Map.new()`, `.set(k, v)`, `.get(k) -> Option[V]`, `.has(k) -> Bool`, `.remove(k) -> Bool`, `.len() -> Int`, `.keys() -> List[K]`.
- `Set[T]`: `Set.new()`, `.insert(v) -> Bool`, `.has(v) -> Bool`, `.remove(v) -> Bool`, `.len() -> Int`.
- `Int32` (`int32_t`, `Int32(lit)`, `Int32.from_int(x)`, `Int32.to_int(x)`, `Int32.to_str(x)`, `Int32.parse(s)`) and `Byte` (`uint8_t`, `Byte(0..=255)`, `Byte.from_int(x)`, `Byte.to_int(x)`).

### 9.4 Typed `Json`, `Net`, and Structured Concurrency (`scope` / `spawn`)
- `Json.encode(val) -> Str` and `Json.decode[T](raw: Str) -> Result[T, Str]` validate schema & `distinct` refinements at boundaries.
- `Net.http_get(url: Str) -> Result[Str, Str]` and `Net.http_post(url: Str, body: Str) -> Result[Str, Str]` require `uses (Net)`, with deterministic `with Net.mock(url, resp)` overrides.
- `scope { let t = spawn expr; let val = t.join(); ... }` spawns OS threads (`pthread`) and guarantees no `Task[T]` escapes `scope` (`E0404`, `E0405`).

### 9.5 Deterministic Memory Cleanup & LSP
- Reference-counted `MnStr` and deterministic scope-exit drops for `Str`, `List`, `Map`, `Set`, and composite structs keep memory usage flat in long-running loops without GC.
- `monster lsp` runs a JSON-RPC Language Server over stdin/stdout providing live diagnostics (`textDocument/publishDiagnostics`), hover types/contracts (`textDocument/hover`), and formatting (`textDocument/formatting`).

---

## 10. v0.3 Closures, Web Server, SQLite, FFI & Toolchain

### 10.1 Closures & Higher-Order List Operations
- Closure syntax: `|x| x * 2`, `|a: Int, b: Int| -> Int { return a + b }`, `|| 42`.
- Function types: `fn(T1, T2) -> Ret`.
- `List[T]` higher-order methods:
  - `list.map(f: fn(T) -> U) -> List[U]`
  - `list.filter(f: fn(T) -> Bool) -> List[T]`
  - `list.any(f: fn(T) -> Bool) -> Bool`
  - `list.all(f: fn(T) -> Bool) -> Bool`
  - `list.each(f: fn(T) -> Unit) -> Unit`

### 10.2 Trusted FFI (`extern fn` behind `uses (Ffi)`)
- `extern "c_symbol" fn name(arg: Type) -> Ret` declares a C ABI binding.
- Calling any `extern` function requires `uses (Ffi)`, keeping application business logic free of unguarded FFI.

### 10.3 Built-in HTTP Server & TLS (`Http`, `Net`)
- Built-in structs:
  - `HttpReq { method: Str, path: Str, body: Str, headers: Map[Str, Str] }`
  - `HttpRes { status: Int, body: Str, content_type: Str }`
- Helpers: `Http.ok(body)`, `Http.json(body)`, `Http.status(code, body)`.
- Server: `Http.serve(port: Port, handler: fn(HttpReq) -> HttpRes) -> Result[Unit, Str]` and `Http.serve_n(port: Port, max_reqs: Int, handler: fn(HttpReq) -> HttpRes) -> Result[Unit, Str]` (requires `uses (Net)`).
- `Net.http_get` / `Net.http_post` support both `http://` and `https://` via OpenSSL when linked.

### 10.4 Built-in SQLite Database (`Db`)
- Requires `uses (Db)`:
  - `Db.open(path: Str) -> Result[DbConn, Str]`
  - `Db.memory() -> Result[DbConn, Str]`
  - `conn.exec(sql: Str, params: List[Str]) -> Result[Int, Str]`
  - `conn.query(sql: Str, params: List[Str]) -> Result[List[Map[Str, Str]], Str]`
  - `conn.close() -> Unit`
- Parameter binding is always parameterized (`sqlite3_bind_text`), preventing SQL injection by construction.

### 10.5 Toolchain & Installer
- `monster new <name>` / `monster init` — scaffold project + `monster.toml`.
- `monster add <path|git-url>` / `monster install` — manage `.monster/deps/` and `monster.lock`.
- `monster doctor` — verify C compiler (`cc`/`gcc`/`clang`), pthreads, SQLite/OpenSSL headers, and `PATH`.
- `monster upgrade` / `monster uninstall` + `install.sh` (`~/.monster/bin/monster`).
