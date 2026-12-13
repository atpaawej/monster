# Monster (`monster` v0.3)

**Monster** is a compiled, memory-safe, **AI-agent-native** programming language combining:
- **C/Rust-tier native performance** (compiles to C11 + `-O3 -pthread` native binaries, no GC, atomic RC + deterministic scope drops)
- **Python-level clarity** (clean syntax, minimal ceremony, closures, SQLite, HTTP server/TLS, batteries-included CLI & LSP)
- **Compiler-enforced reliability guardrails** so AI coding agents cannot silently introduce bugs

See [SPEC.md](SPEC.md) for the full language specification.

## Installation

From GitHub Releases (once repo is public):
```sh
curl -fsSL https://raw.githubusercontent.com/atpaawej/monster/main/install.sh | sh
```

From a local clone:
```sh
./install.sh --local
```

Then verify your environment:
```sh
monster doctor
```

## What's Included (v0.1 → v0.3)
- **Core Reliability Guardrails:** Zero `any`/`null`/`unsafe`/shadowing (`E0201`), unused checks (`E0202`), exhaustive `match` (`E0205`), branded & refined `distinct ... where ...` types (`E0301`/`E0302`), safe indexing & division (`E0303`), explicit capabilities (`Io`, `Clock`, `Env`, `Rand`, `Fs`, `Net`, `Db`, `Ffi`), and deterministic `with Cap.mock(...)` testing.
- **Value-Oriented OOP & Generics:** `impl` methods (`self`/`mut self`), static-dispatch `trait` interfaces, monomorphized `[T]` / `[T: Bound]` generics, `Map[K, V]`, `Set[T]`, `Int32`, and `Byte`.
- **Closures & Higher-Order Lists:** `|x| expr` closures with `.map`, `.filter`, `.any`, `.all`, and `.each`.
- **Built-in Web Server, TLS & SQLite:** `Http.serve` / `Http.serve_n`, OpenSSL `https://` client support (`Net.http_get`/`post`), typed `Json.encode`/`Json.decode[T]`, and parameterized SQLite (`Db.open`, `Db.memory`, `.exec`, `.query`).
- **Structured Concurrency & Deterministic RC:** `scope { spawn ... }` over POSIX pthreads with compile-time non-escaping `Task[T]` handles, plus atomic RC strings and scope-exit drops (~1.5 MB RSS across 1M string concats).
- **Full Toolchain & LSP:** `monster new`, `init`, `add`, `install`, `check [--json]`, `build`, `run`, `test`, `fmt [--check]`, `ctx`, `lsp`, `doctor`, `upgrade`, `uninstall`.

## Measured Benchmarks

Prime Counting (`<= 500,000`, `41538` primes, 3 runs each except Python 1 run):

| Language | Best Time | Median Time | Binary Size |
| :--- | ---: | ---: | ---: |
| **Monster** (`Int32`, `gcc -O3`) | **90.83 ms** | **99.04 ms** | **17 KB** |
| **C** (`gcc -O3`, `int32_t`) | 89.82 ms | 97.94 ms | 16 KB |
| **Rust** (`rustc -O`, `i32`) | 92.13 ms | 92.28 ms | 4.4 MB |
| **Bun** (JS JIT) | 108.62 ms | 110.77 ms | — |
| **Node.js** (V8 JIT) | 175.74 ms | 180.04 ms | — |
| **Python 3** | 2007.78 ms | 2007.78 ms | — |

## Quick Start

```bash
monster new my_app
cd my_app
monster check
monster test
monster run

# Run the Web Server + SQLite + Closures example
monster run examples/v03_web_sqlite.mon
```
