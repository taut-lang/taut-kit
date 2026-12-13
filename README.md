# taut-kit

**100% Pure-Taut, zero-dependency, formally verified foundation libraries** shared across the `taut-lang` compiler and runtime ecosystem (`taut`, `kova`, `p9ir`, `plumb`, `anvil`, `spindle`).

- **0 C / 0 Python / 0 Rust**: every library, CLI tool, DocTest runner, and Lean 4 auditor is written in Pure Taut.
- **Direct-Production Formal Verification**: `coro_kit/kernels.taut` is checked under `--strict-overflow` and exported directly to Lean 4 (`13/13` zero-`sorry` certificates), backed by `26/26` universal theorems in `proofs/lean4/TautKitMetatheory.lean` (`0 sorry`, standard axioms `[propext, Quot.sound]` only) and `18/18` Marmot-style SHA-256 token pins in `verify/pins.txt`.
- **Strict `D-53` Receipt Transparency**: every verification report keeps `L0Fast`, `L1-Z3`, `L2 ModelCheck`, `L3 Lean 4 Direct`, `L3 Lean 4 Metatheory`, and source pins strictly separated — heterogeneous proof layers are never summed.

---

## Packages (Phase 1)

| Package | Role | Key Types & APIs |
|---|---|---|
| [`diag/`](diag/) | Unified Compiler Diagnostics, SARIF v2.1.0 & LSP | `SourceMap`, `SourceFile`, `Span`, `Diagnostic`, `Label`, `Severity`, `SarifReport`, `to_lsp_diagnostic_json`, `json_escape` |
| [`verifykit/`](verifykit/) | Marmot Token Pins, Direct-Production Lean 4 Auditor & `D-53` Receipt | `PinManifest`, `hash_fn_tokens`, `verify_pins`, `run_pin_self_test`, `Lean4AuditConfig`, `run_lean4_audit`, `VerificationReceipt` |
| [`testkit/`](testkit/) | E2E, Differential & Pure-Taut **DocTest** Runner | `TestRunner`, `TestCase`, `TestOutcome`, `first_diff_line`, `DocTestRunner`, `extract_markdown_doctests`, `extract_taut_comment_doctests` |
| [`benchkit/`](benchkit/) | Benchmark Harness, Markdown Tables & `site/metrics.json` | `BenchSample`, `BenchStats`, `BenchRow`, `MetricsReport`, `format_us_as_ms`, `format_speedup_x100` |
| [`coro_kit/`](coro_kit/) | Formally Verified 4-Stage Stackless Coroutine MIR Engine | `CallGraph` (`MaySuspend` + `StaticParam`), `CoroMirFn` (backward liveness), `pack_coro_frame` (disjoint-state union + GC `ptrdata` prefix), `@verify.checkfree` `kernels.taut` |

---

## Using `taut-kit` as a `taut.toml` Git Dependency

```toml
[dependencies]
taut_kit = { git = "https://github.com/taut-lang/taut-kit.git", rev = "<commit-sha>" }
```

Then import any module cleanly:

```taut,ignore
import taut_kit.diag
import taut_kit.verifykit
import taut_kit.testkit
import taut_kit.benchkit
import taut_kit.coro_kit
```

---

## Tested Examples (Executed by `tools/doctest/main.taut`)

### 1. Multi-Label Diagnostics & SARIF v2.1.0 (`diag`)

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

### 2. Semantic Token-Hash Pins & Strict `D-53` Receipts (`verifykit`)

```taut
import verifykit

match verifykit.run_pin_self_test() {
    Ok(ok) => { assert ok }
    Err(_) => { assert false }
}
let receipt = verifykit.VerificationReceipt.new("demo", "0.1.0", "HEAD")
    .with_layers(42, 3, 0, 13, 26, 18, 0)
assert receipt.is_clean()
let j = receipt.to_json()
assert j.contains("\"d53_non_conflating\": true")
assert !j.contains("\"total_proved\"")
```

### 3. 4-Stage Stackless Coroutine Frame Packing (`coro_kit`)

```taut
import coro_kit

var cg = coro_kit.CallGraph.new()
let f_plain = cg.add_fn("inc", coro_kit.SuspendEffect.Plain)
let f_hof = cg.add_fn("map", coro_kit.SuspendEffect.StaticParam)
let f_caller = cg.add_fn("caller", coro_kit.SuspendEffect.Plain)
cg.add_hof_call(f_caller, f_hof, f_plain)
let eff = cg.solve_fixed_point()
assert eff.converged && !eff.needs_frame(f_caller)

let aligned = coro_kit.coro_align_up(19, 8)
assert aligned == 24
```

### 4. Compile-Fail Negative Control (`compile_fail`)

```taut,compile_fail
import coro_kit

let bad = coro_kit.coro_align_up(-1, 8)
```

---

## Local Verification Commands

```bash
taut fmt --check diag verifykit testkit benchkit coro_kit tests tools
taut check coro_kit/kernels.taut --strict-overflow
taut test tests/unit_test.taut --backend kova
taut test tests/unit_test.taut --backend aot
taut run tools/check_pins/main.taut --backend kova
taut run tools/verify_lean4/main.taut --backend kova
taut run tools/doctest/main.taut --backend kova
taut coverage tests/unit_test.taut --backend kova --max-unknown 0
```
