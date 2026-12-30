# taut-kit

**Zero-dependency, formally verified Pure-Taut foundation libraries powering the entire `taut-lang` compiler, runtime, and microkernel ecosystem.**

[![CI](https://github.com/taut-lang/taut-kit/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/taut-kit/actions/workflows/ci.yml)
[![Pre-1.0](https://img.shields.io/badge/status-pre--1.0%20(v0.2.0)-f59e0b)](taut.toml)
[![Lean 4](https://img.shields.io/badge/Lean%204.36-924%20Theorems%20%C2%B7%200%20sorry-10b981)](proofs/lean4/TautKitMetatheory.lean)
[![Proof Coverage](https://img.shields.io/badge/Proof%20Coverage-1%2C781%2F1%2C781%20%C2%B7%2014%2F14%20LOCKED__100-0ea5e9)](verify/proof_coverage_allowlist.txt)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

`taut-kit` provides **8 zero-dependency Pure-Taut packages** (plus a zero-duplication `kova_kbc/` compatibility shim) and **6 standalone CLI tools** — diagnostics & SARIF, SHA-256 proof pinning & Lean 4 auditing, DocTests, stackless coroutine MIR packing, CLI parsing, Wadler-Lindig formatting & style linting (`lint_style 0.12.0`, 35 rules `S001`–`S067`), borrow-free SWAR64 scanners, and the canonical Kova KBC v1/v2 + KIR SDK — with **0 C, 0 Python, 0 Rust** and **100.00%** full-repo proof coverage.

---

## Why `taut-kit`?

- **Single Source of Truth Across the Ecosystem**: Shared directly via `taut.toml` across [`taut`](https://github.com/taut-lang/taut), [`kova`](https://github.com/taut-lang/kova), [`gantry`](https://github.com/taut-lang/gantry), [`carve`](https://github.com/taut-lang/carve), [`pivot`](https://github.com/taut-lang/pivot), [`wasmvm`](https://github.com/taut-lang/wasmvm), [`keel`](https://github.com/taut-lang/keel), and [`p9ir`](https://github.com/taut-lang/p9ir) — eliminating duplicated diagnostics, KBC encoders, pin checkers, and SWAR64 scanners.
- **Zero-Heap / Zero-CoW Tier-3 Velocity**: Layer-0 [`swar_scan/`](swar_scan/) provides borrow-free `@mem.no_heap` / `@mem.no_cow` 64-bit SWAR scanners; `kova_sdk/` bulk 64-bit LE KBC codecs deliver **`6.25×` faster encode / `3.50×` faster decode**; and `lint_style`, `check_pins`, and `verify_lean4` scale deterministically across cores (`--jobs N`, `j=1 == j=4 == j=8`).
- **Dual-Solver Verified & Strict `D-53` Receipts**: **`1,781 / 1,781` (`100.00%`)** safe functions locked (`14/14 LOCKED_100`, `0 ALLOWLIST`), **`924`** `0-sorry` Lean 4.36.0 theorems independently re-verified by **both Lean 4 `v4.36.0` and `taut-lean --strict --no-cache`**, **`184 / 184`** SHA-256 token-hash pins, and `VerificationReceipt` enforcing non-conflating `D-53` reporting.
- **Executable Documentation**: Every code snippet below is compiled and executed on every CI push by `taut-kit`'s own Pure-Taut [`testkit.DocTestRunner`](testkit/) (`tools/doctest`).

---

## Foundation Packages

| Package | Role | Key Types & APIs |
|---|---|---|
| [`swar_scan/`](swar_scan/) | Layer-0 Borrow-Free `@mem.no_heap` / `@mem.no_cow` SWAR64 Scanners | `swar_has_zero_byte`, `swar_has_byte_eq`, `swar_skip_ascii_ws`, `swar_find_byte`, `swar_count_newlines`, `swar_scan_string_safe` |
| [`diag/`](diag/) | Unified Compiler Diagnostics, SARIF v2.1.0 & LSP | `FileId`, `SourceMap`, `Span`, `Diagnostic` (`.to_lsp_json`), `Label`, `Severity`, `SarifReport` |
| [`verifykit/`](verifykit/) | Marmot SHA-256 Pins, Lean 4 + Lake Auditor & `D-53` Receipts | `PinManifest`, `NativePinAuditConfig`, `Lean4AuditConfig`, `LeanAxiomAudit`, `verify_lake_workspace`, `VerificationReceipt` |
| [`testkit/`](testkit/) | E2E, Differential & Pure-Taut DocTest Runner | `TestRunner`, `TestCase`, `first_diff_line`, `DocTestRunner`, `DocTestMode`, `DocTestBlock` |
| [`coro_kit/`](coro_kit/) | Verified 4-Stage Stackless Coroutine MIR Engine | `CallGraph` (`MaySuspend` + `StaticParam`), `CoroMirFn` (liveness, disjoint-state frame packing, GC `ptrdata` prefix) |
| [`cli_kit/`](cli_kit/) | Declarative CLI Parser, Subcommands & Terminal Tables | `CliApp` (`.parse`/`.parse_env`), `Command`, `FlagSpec`, `ParsedArgs`, `Table`, `ProgressBar` |
| [`fmt_lint/`](fmt_lint/) | Wadler-Lindig Pretty-Printer, Auto-Fix & `lint_style` (`S001`–`S067`) | `Doc`, `LintRule`, `FixEngine` (+ SARIF), `OopStyleLinter`, `StyleLinter` (`35` rules incl. `S065`–`S067` anti-boilerplate) |
| [`kova_sdk/`](kova_sdk/) | Canonical KBC v1/v2 + `TargetCaps` + KIR Builder + `LibKova` + Tiered JIT | `KbcStreamBuf` (bulk 64-bit LE), `KbcBuilder`, `KbcModuleBuilder`, `KirFuncBuilder`, `TargetTriple`, `LibKova`, `TieredJitScheduler` |
| [`kova_kbc/`](kova_kbc/) | Zero-Duplication Compatibility Re-Export Shim | `pub import kova_sdk.*` |

---

## 30-Second Quickstart & Verified Examples

Add `taut-kit` to your `taut.toml`:

```toml
[dependencies]
taut_kit = { git = "https://github.com/taut-lang/taut-kit.git", rev = "<commit-sha>" }
```

Import any module cleanly (`taut,ignore` skipped by DocTest):

```taut,ignore
import taut_kit.swar_scan
import taut_kit.diag
import taut_kit.verifykit
import taut_kit.testkit
import taut_kit.coro_kit
import taut_kit.cli_kit
import taut_kit.fmt_lint
import taut_kit.kova_sdk
```

Run the full test, DocTest, pin, proof-coverage, and Lean 4 suites locally:

```bash
taut test tests/ --backend kova && taut test tests/ --backend aot
taut build tools/doctest/main.taut              --backend kova --opt O2 -o build/doctest              && ./build/doctest
taut build tools/check_pins/main.taut           --backend kova --opt O2 -o build/check_pins           && ./build/check_pins --self-test
taut build tools/check_proof_coverage/main.taut --backend kova --opt O2 -o build/check_proof_coverage && ./build/check_proof_coverage --self-test --manifest verify/proof_coverage_allowlist.txt
taut build tools/verify_lean4/main.taut         --backend kova --opt O2 -o build/verify_lean4         && ./build/verify_lean4
```

### Live DocTests (Executed on `README.md` by `tools/doctest`)

```taut
import diag

var sm = diag.SourceMap.new()
let fid = sm.add_file("app.taut", "fn f(x Int) Int {\n    x + 1\n}\n")
let d = diag.Diagnostic.error("E0402", "postcondition check failed")
    .with_label(diag.Label.primary(diag.Span.new(fid, 22, 27), "overflow risk"))
let rendered = d.render(sm, false)
assert rendered.contains("--> app.taut:2:5")
assert rendered.contains("^^^^^ overflow risk")
```

```taut
import verifykit

match verifykit.run_pin_self_test() {
    Ok(ok) => { assert ok }
    Err(_) => { assert false }
}
let receipt = verifykit.VerificationReceipt.new("demo", "0.1.0", "HEAD")
    .with_layers(42, 3, 0, 34, 40, 33, 0)
assert receipt.is_clean() && receipt.to_json().contains("\"d53_non_conflating\": true")
assert !receipt.to_json().contains("\"total_proved\"")
```

```taut
import coro_kit

var cg = coro_kit.CallGraph.new()
let f_plain = cg.add_fn("inc", coro_kit.SuspendEffect.Plain)
let f_hof = cg.add_fn("map", coro_kit.SuspendEffect.StaticParam)
let f_caller = cg.add_fn("caller", coro_kit.SuspendEffect.Plain)
cg.add_hof_call(f_caller, f_hof, f_plain)
let eff = cg.solve_fixed_point()
assert eff.converged && !eff.needs_frame(f_caller) && coro_kit.coro_align_up(19, 8) == 24
```

```taut
import cli_kit

let app = cli_kit.CliApp.new("kit", "0.2.0", "Demo")
    .with_command(cli_kit.Command.new("check", "Verify files").with_flag(cli_kit.FlagSpec.bool_flag("strict", "s", "Strict")))
match app.parse(["check", "-s", "main.taut"]) {
    Ok(pa) => { assert pa.command == "check" && pa.has_flag("strict") && pa.positional(0).unwrap_or("") == "main.taut" }
    Err(_) => { assert false }
}
```

```taut
import fmt_lint

let d = fmt_lint.Doc.group(
    fmt_lint.Doc.text("f(")
    .then(fmt_lint.Doc.nest(2, fmt_lint.Doc.softline().then(fmt_lint.Doc.text("x,")).then(fmt_lint.Doc.line()).then(fmt_lint.Doc.text("y"))))
    .then(fmt_lint.Doc.softline())
    .then(fmt_lint.Doc.text(")"))
)
assert d.render(40) == "f(x, y)" && d.render(6) == "f(\n  x,\n  y\n)"
```

```taut
import kova_sdk

var fb = kova_sdk.KirFuncBuilder.new("id", [kova_sdk.KirType.I64], kova_sdk.KirType.I64)
fb.emit_ret(fb.param(0))
assert fb.render().contains("ret.i64 %v0")
assert kova_sdk.jit_next_tier(3, 100, 10, 50, 0, 1, 1, 3) == 4
```

Compile-fail negative control (`taut,compile_fail` verifies contract rejection):

```taut,compile_fail
import coro_kit

let bad = coro_kit.coro_align_up(-1, 8)
```

---

## Verified Performance & Footprint Scorecard

Measured across `taut-kit`'s Tier-3 test & benchmark suites (`tests/tier3_swar_parallel_kbc_test.taut`, `tests/swar_scan_test.taut`, `tests/style_s065_s067_test.taut`) on Kova `-O0`/`-O2` and LLVM AOT `-O2`:

| Component | Verified Gain / Property | Correctness & Footprint Guarantee |
|---|---|---|
| `kova_sdk` Bulk 64-bit LE KBC Codec | **`6.25×` faster encode · `3.50×` faster decode** | Bit-exact roundtrip parity, pre-sized buffers, zero-CoW fast path |
| `swar_scan` Borrow-Free SWAR64 | 8 bytes/word zero-CoW `inout Bytes` scanning | Exhaustively tested across all `256` byte values × `8` lanes + `<8`B tails + Lean 4 proved |
| `fmt_lint` `FileLexCache` + `--jobs N` | Eliminates 7–8 redundant file lexes; parallel workers | Deterministic canonical output (`j=1 == j=4 == j=8`); `35` rules (`lint_style 0.12.0`) |
| Full Test & DocTest Suite | **`91 / 91` unit tests** + **`7 / 7` README DocTests** | **`live=0`** zero Perceus leaks on both Kova and LLVM AOT; `0` external dependencies |

> **Honest Pre-1.0 Gaps**: `taut-kit` is pre-1.0 (`v0.2.0`), so APIs may still evolve across minor releases before `1.0`. `taut-kit` does not bundle standalone `docs/` guides yet (documentation lives in this README and inline module contracts), and `kova_sdk` retains `17` audited dynamic-loader FFI boundaries (`verifykit`: `2`) for POSIX/Windows `dlopen`/`LoadLibraryA` `libkova` bindings.

---

## Formal Verification Architecture

Every production kernel package (`swar_scan`, `coro_kit`, `fmt_lint`, `kova_sdk`, `verifykit`) is exported directly to Lean 4 and dual-checked by both Lean 4.36.0 and `taut-lean --strict --no-cache` (`D-53` separated layers):

```mermaid
flowchart LR
    SWAR["swar_scan/ (Layer-0 Borrow-Free SWAR64)"] --> FMT["fmt_lint/ (Wadler-Lindig + 35 Lint Rules)"]
    DIAG["diag/ (SourceMap + SARIF v2.1 + LSP)"] --> FMT
    DIAG --> VER["verifykit/ (Pins + Lean 4 Auditor + D-53)"]
    CLI["cli_kit/ (Declarative CLI + Tables)"] --> TOOLS["tools/ (lint_style, doctest, check_pins, verify_lean4)"]
    TEST["testkit/ (E2E + DocTestRunner)"] --> TOOLS
    CORO["coro_kit/ (4-Stage Stackless Coroutine MIR)"] --> ECO["Taut Ecosystem (taut, kova, gantry, carve, pivot, wasmvm, keel)"]
    KSDK["kova_sdk/ + kova_kbc/ (KBC v1/v2 + KIR + LibKova)"] --> ECO
    FMT --> TOOLS
    VER --> TOOLS

    T1["Tier 1: Taut L0/L1-Z3 (1,781/1,781 = 100.00% Safe)"] -.-> KSDK
    T3["Tier 3: Lean 4.36.0 + taut-lean (924 Theorems, 0 sorry)"] -.-> SWAR
    PINS["Source Pins (184/184 SHA-256 Token Hashes)"] -.-> T3
```

| Verification Layer (`D-53`) | Engine / Gate | Verified Coverage | Audit Standard |
|---|---|---|---|
| **Tier 1 · Static Proof Coverage** | `taut check` + `tools/check_proof_coverage` | **`1,781 / 1,781` (`100.00%`)** safe functions · **`14 / 14 LOCKED_100`** · **`0 ALLOWLIST`** | `19` audited FFI boundaries (`kova_sdk=17`, `verifykit=2`), `0` safe gaps, `0` `W0466` |
| **Tier 3 · Direct + Metatheory Lean 4** | `tools/verify_lean4` (`Lean v4.36.0` + `taut-lean --strict --no-cache`) | **`924` audited theorems · `0 sorry`** (`363` direct-exported + `561` metatheory across 2 Lean modules) | Standard axioms `[propext, Classical.choice, Quot.sound]` only; `0` drift on `TautSpecDefs.lean` + `lake build` PASS |
| **Source-to-Proof Pinning** | `tools/check_pins --self-test` ([`verify/pins.txt`](verify/pins.txt)) | **`184 / 184` PASS** (canonical lexer-token SHA-256 hashes) | Fail-closed on 1-token source drift |
| **Unit, DocTest & Style Gates** | `taut test` + `tools/doctest` + `tools/lint_style` | **`91 / 91`** unit (`live=0`), **`7 / 7`** README DocTests, `0` `S001`–`S067` / `arch_dag.txt` violations | Verified on macOS ARM64, Linux x86_64, and Windows x86_64 CI |

---

## Ecosystem Map

- **[`taut-lang/taut`](https://github.com/taut-lang/taut)** — Pure-Taut formally verified systems language & self-hosting compiler.
- **[`taut-lang/kova`](https://github.com/taut-lang/kova)** — Zero-LLVM verified native codegen backend & `libkova` engine.
- **[`taut-lang/gantry`](https://github.com/taut-lang/gantry)** (Go) · **[`taut-lang/carve`](https://github.com/taut-lang/carve)** (C/C++) · **[`taut-lang/pivot`](https://github.com/taut-lang/pivot)** (Python 3.14t) · **[`taut-lang/wasmvm`](https://github.com/taut-lang/wasmvm)** (Wasm 3.0) · **[`taut-lang/keel`](https://github.com/taut-lang/keel)** (Microkernel OS) — Flagship `100.00% LOCKED_100` consumers of `taut-kit`.
- **[Live Taut Arena Dashboard](https://taut-lang.github.io/taut-arena/)** · **[Live Taut Leaderboards](https://taut-lang.github.io/taut-leaderboards/)** — Continuous cross-ecosystem verification and benchmark scoreboards.

---

## Contributing & License

Contributions are welcome — run `taut fmt --check`, `taut test tests/ --backend kova`, `tools/doctest`, `tools/check_pins --self-test`, `tools/check_proof_coverage`, and `tools/verify_lean4` before opening a PR.
All changes must preserve `14/14 LOCKED_100` (`0 ALLOWLIST`), `7/7` README DocTests, and `0 sorry` Lean 4 proof invariants.
Licensed under the **Apache License 2.0** — see [LICENSE](LICENSE).
