# Monster (`monster`)

**Monster** is a compiled, memory-safe, **AI-agent-native** programming language combining:
- **C/Rust-tier native performance** (compiles to C11 + `gcc -O2` native binaries, no GC)
- **Python-level clarity** (clean syntax, minimal ceremony, batteries-included CLI)
- **Compiler-enforced reliability guardrails** so AI coding agents cannot silently introduce bugs

See [SPEC.md](SPEC.md) for the full language specification.

## Anti-Mistake Guarantees (Built Into the Compiler)

- **Zero escape hatches:** No `any`, no `null`, no `undefined`, no `unsafe`, no unchecked casts, no thrown exceptions, no variable shadowing (`E0201`), no unused locals (`E0202`), no implicit `Int` → `Float` coercions.
- **Explicit capabilities & typed errors:** Functions declare `! ErrorType` and `uses (Io, Clock, Env, Rand)`. Pure functions cannot sneak in side effects (`E0401`), and fallible calls must be handled or propagated (`E0403`).
- **Deterministic capability mocking:** Swap `Clock.fixed(...)`, `Env.mock(...)`, or `Rand.seeded(...)` in `with ... { ... }` blocks—zero flaky tests.
- **Branded & refined types:** `type UserId = distinct Str where len > 0` and `type Port = distinct Int where 1..65535` verify literals at compile time (`E0301`) and require explicit `.parse()` at runtime boundaries (`E0302`).
- **Safe indexing & division:** `list[i]` returns `Option[T]`. Integer `/` and `%` reject `0` and unrefined runtime divisors (`E0303`).
- **Exhaustive `match`:** Missing variants on `enum`, `error`, `Option`, `Result`, or `Bool` fail compilation with exact missing patterns (`E0205`).
- **Agent-first CLI:** `monster check --json` outputs machine-readable diagnostics with `rule`, `hint`, and `fix`; `monster ctx` outputs token-compact API contracts.

## Quick Start

```bash
# Build the compiler
cargo build --release

# Type, refinement, and effect check (human or JSON)
cargo run -- check examples/billing.mon
cargo run -- check --json examples/agent_guardrails.mon

# Compile and run a Monster program natively
cargo run -- run examples/billing.mon

# Run inline test blocks natively
cargo run -- test examples/billing.mon

# Canonical formatting
cargo run -- fmt --check examples/billing.mon

# Compact AI-agent API/contract context
cargo run -- ctx examples/billing.mon
```

## Example (`examples/billing.mon`)

```rust
type UserId = distinct Str where len > 0
type Cents = distinct Int where it >= 0
type Percent = distinct Int where 0..=100

fn discount_cents(price: Cents, pct: Percent) -> Int {
    let raw = (price.value * pct.value) / 100
    return price.value - raw
}
```
