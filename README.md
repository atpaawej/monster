# Monster (`monster` v0.2)

**Monster** is a compiled, memory-safe, **AI-agent-native** programming language combining:
- **C/Rust-tier native performance** (compiles to C11 + `gcc -O3 -pthread` native binaries, no GC, atomic RC + deterministic scope drops)
- **Python-level clarity** (clean syntax, minimal ceremony, batteries-included CLI & LSP)
- **Compiler-enforced reliability guardrails** so AI coding agents cannot silently introduce bugs

See [SPEC.md](SPEC.md) for the full language specification.

## What's New in v0.2
- **Value-Oriented OOP (`impl` & `trait`):** Methods with `self` / `mut self` and static-dispatch traits—zero inheritance bugs.
- **Multi-File Modules & Manifest (`import`, `pub`, `monster.toml`):** Explicit visibility (`E0503`), cycle detection (`E0501`), and project manifests.
- **Generics, `Map[K, V]`, `Set[T]`, `Int32`, `Byte`:** Monomorphized generics with trait bounds (`E0206`) and value-semantic hash maps/sets.
- **Typed `Json` & `Net` Capabilities:** `Json.encode` / `Json.decode[T]` with compile-time schema & refinement validation, plus POSIX HTTP/1.1 `Net.http_get` / `Net.http_post` and `with Net.mock(...)`.
- **Structured Concurrency (`scope` / `spawn`):** OS-thread parallelism (`pthread`) where spawned `Task[T]` handles cannot escape `scope` (`E0404`, `E0405`).
- **Deterministic Memory Cleanup:** Atomic refcounted `MnStr` + scope-exit `mn_drop_*` keeps long-running loops at flat ~1.5 MB RSS with zero GC.
- **Built-in Language Server (`monster lsp`):** JSON-RPC stdio server with live diagnostics, hover signatures, and formatting.

## Measured Benchmarks

Prime Counting (`<= 500,000`, `41538` primes, 3 runs each except Python 1 run):

| Language | Best Time | Median Time | Binary Size |
| :--- | ---: | ---: | ---: |
| **Monster v0.2** (`Int32`, `gcc -O3`) | **90.83 ms** | **99.04 ms** | **17 KB** |
| **C** (`gcc -O3`, `int32_t`) | 89.82 ms | 97.94 ms | 16 KB |
| **Rust** (`rustc -O`, `i32`) | 92.13 ms | 92.28 ms | 4.4 MB |
| **Bun** (JS JIT) | 108.62 ms | 110.77 ms | — |
| **Node.js** (V8 JIT) | 175.74 ms | 180.04 ms | — |
| **Python 3** | 2007.78 ms | 2007.78 ms | — |

Additional v0.2 measurements:
- **1,000,000 string concatenations (`Str.concat` loop):** **121.84 ms**, peak RSS **1,568 KB** (~1.5 MB flat memory)
- **`monster check` (multi-file v0.2 showcase):** **2.07 ms min / 2.18 ms avg**
- **`monster lsp` round-trip (`initialize` + `didOpen` + `hover` + `shutdown`):** **1.76 ms**

## Quick Start

```bash
# Build the compiler
cargo build --release

# Run the multi-file v0.2 showcase (traits, generics, Json, Map/Set, Net mock, pthreads)
./target/release/monster run examples/v02_showcase/main.mon
./target/release/monster test examples/v02_showcase/main.mon

# JSON diagnostics & compact AI-agent context
./target/release/monster check --json examples/agent_guardrails.mon
./target/release/monster ctx examples/v02_showcase/models.mon

# Start LSP server (stdio)
./target/release/monster lsp
```
