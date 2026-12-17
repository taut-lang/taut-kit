# taut-kit

**100% Pure-Taut, zero-dependency, formally verified foundation libraries** shared across the `taut-lang` compiler, runtime, and microkernel ecosystem (`taut`, `kova`, `p9ir`, `carve`, `gantry`, `pivot`, `wasmvm`, `keel`).

- **0 C / 0 Python / 0 Rust**: all **10 unified libraries**, CLI tools, DocTest runner, and Lean 4 kernel auditor are written in Pure Taut.
- **Direct-Production Formal Verification**: `coro_kit/kernels.taut`, `fmt_lint/kernels.taut`, and `kova_kbc/kernels.taut` (re-exported via `kova_sdk`) are exported directly to Lean 4 (`64/64` zero-`sorry` certificates), backed by `41/41` universal theorems in `proofs/lean4/TautKitMetatheory.lean` (`105` live Lean 4 theorems total, `0 sorry`, standard Lean axioms only) and `38/38` Marmot-style SHA-256 token pins in `verify/pins.txt` (plus compiler-native `taut verify-proofs` wrapper in `verifykit/`).
- **Strict `D-53` Receipt Transparency**: every verification report keeps `L0Fast`, `L1-Z3`, `L2 ModelCheck`, `L3 Lean 4 Direct`, `L3 Lean 4 Metatheory`, and source pins strictly separated — heterogeneous proof layers are never summed.

---

## All 10 Foundation Packages

| Package | Role | Key Types & APIs |
|---|---|---|
| [`diag/`](diag/) | Unified Compiler Diagnostics, SARIF v2.1.0 & LSP | `FileId`, `SourceMap`, `SourceFile`, `Span`, `Diagnostic` (`.to_lsp_json`), `Label`, `Severity`, `SarifReport`, `json_escape` |
| [`verifykit/`](verifykit/) | Marmot Token Pins, Compiler-Native `verify-proofs`, Direct Lean 4 + Lake Auditor & `D-53` Receipt | `PinManifest` (`.verify_text`), `NativePinAuditConfig` (`.verify`), `Lean4AuditConfig` (`.run`), `LeanAxiomAudit`, `verify_lake_workspace`, `VerificationReceipt` |
| [`testkit/`](testkit/) | E2E, Differential & Pure-Taut **DocTest** Runner | `TestRunner`, `TestCase`, `TestOutcome`, `first_diff_line`, `DocTestRunner`, `DocTestMode`, `DocTestBlock` (`.extract_markdown`/`.extract_taut_comments`) |
| [`benchkit/`](benchkit/) | Benchmark Harness, FNV-1a Checksums, Markdown Tables & `site/metrics.json` | `BenchSample`, `BenchStats`, `BenchRow`, `MetricsReport`, `fnv1a_64_bytes`, `fnv1a_64_hex`, `format_us_as_ms`, `format_speedup_x100` |
| [`coro_kit/`](coro_kit/) | Formally Verified 4-Stage Stackless Coroutine MIR Engine | `CallGraph` (`MaySuspend` + `StaticParam`), `CoroMirFn` (backward liveness + `.pack_frame`/`.compile_frame` disjoint-state union & GC `ptrdata` prefix), `@verify.checkfree` `kernels.taut` |
| [`cli_kit/`](cli_kit/) | Declarative CLI Parser (`std.os.args.argv()`), Subcommands & Terminal Tables | `CliApp` (`.parse`/`.parse_env`), `host_argv`, `host_program_args`, `Command`, `FlagSpec`, `ParsedArgs`, `Table` (Unicode/ASCII), `ProgressBar` |
| [`lsp_kit/`](lsp_kit/) | Reusable LSP 3.17 JSON-RPC 2.0 & VFS Server Skeleton | `JsonRpcCodec` (`.build_publish_diagnostics`/`.build_proof_goals_notification`), `JsonRpcStream`, `DocumentStore`, `ServerCapabilities`, `Hover`, `Location`, `CompletionItem` (`.encode_list`), `CodeAction`, `InlayHint`, `SemanticToken` (`.encode_delta`/`.encode_json`) |
| [`fmt_lint/`](fmt_lint/) | Wadler-Lindig Pretty-Printer, Declarative Lint/Auto-Fix & OOP Style Guard | `Doc` (`text`/`line`/`softline`/`hardline`/`nest`/`group`/`sep_by`/`render`), `LintRule`, `LintFinding`, `TextEdit`, `FixEngine` (+ SARIF), `OopStyleLinter`, `@verify.checkfree` `kernels.taut` |
| [`kova_kbc/`](kova_kbc/) | Pure Zero-OS / Zero-FFI / Zero-Crypto `.kbc` v1 Binary SSA IR Builder, Read-Only SSA View, Typed KIR Builder & Target Triples | `KbcBuilder` (`.encode_module` + read-only `.block_insts`/`.block_param_vids`/`.branch_descs`/`.const_pool`/`.vreg_pool`), `KbcInst`, `KbcBr`, `KbcSw`, `KbcModuleBuilder`, `KbcHeaderInfo`, `TargetTriple`, `VRegId`, `BlockId`, `KirModuleBuilder`, `KirFuncBuilder`, `@verify.checkfree` `kernels.taut` |
| [`kova_sdk/`](kova_sdk/) | Cross-OS `libkova` Dynamic FFI Loader, KJIT W^X Publisher, Tiered JIT/OSR Scheduler & Backwards-Compatible `kova_kbc` Re-Export Facade | `pub import kova_kbc.*`, `LibKova` (`dlopen`/`LoadLibraryA`), `KjitCompiledBlob`/`KjitCompiledModule` (`.publish_exec` W^X `std.os.vmem`), `TieredJitScheduler` |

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
import taut_kit.cli_kit
import taut_kit.lsp_kit
import taut_kit.fmt_lint
import taut_kit.kova_kbc
import taut_kit.kova_sdk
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
    .with_layers(42, 3, 0, 34, 40, 33, 0)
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
assert coro_kit.coro_align_up(19, 8) == 24
```

### 4. Declarative CLI Subcommand Parsing & Tables (`cli_kit`)

```taut
import cli_kit

let app = cli_kit.CliApp.new("kit", "0.2.0", "Demo")
    .with_command(
        cli_kit.Command.new("check", "Verify files")
        .with_flag(cli_kit.FlagSpec.bool_flag("strict", "s", "Strict mode"))
    )
match app.parse(["check", "-s", "main.taut"]) {
    Ok(pa) => {
        assert pa.command == "check" && pa.has_flag("strict")
        assert pa.positional(0).unwrap_or("") == "main.taut"
    }
    Err(_) => { assert false }
}
```

### 5. LSP 3.17 JSON-RPC Framing & Incremental VFS (`lsp_kit`)

```taut
import lsp_kit

let msg = lsp_kit.JsonRpcCodec.build_notification("taut/proofGoals", "{\"goals\":[]}")
var stream = lsp_kit.JsonRpcStream.new()
stream.feed(lsp_kit.JsonRpcCodec.frame(msg))
match stream.try_pop() {
    Ok(Some(got)) => { assert got == msg }
    _ => { assert false }
}
```

### 6. Wadler-Lindig Pretty-Printing & Disjoint Auto-Fix (`fmt_lint`)

```taut
import fmt_lint

let d = fmt_lint.Doc.group(
    fmt_lint.Doc.text("f(")
    .then(fmt_lint.Doc.nest(2, fmt_lint.Doc.softline().then(fmt_lint.Doc.text("x,")).then(fmt_lint.Doc.line()).then(fmt_lint.Doc.text("y"))))
    .then(fmt_lint.Doc.softline())
    .then(fmt_lint.Doc.text(")"))
)
assert d.render(40) == "f(x, y)"
assert d.render(6) == "f(\n  x,\n  y\n)"
```

### 7. Typed Kova KIR Builder & Tiered JIT/OSR Scheduler (`kova_sdk`)

```taut
import kova_sdk

var fb = kova_sdk.KirFuncBuilder.new("id", [kova_sdk.KirType.I64], kova_sdk.KirType.I64)
fb.emit_ret(fb.param(0))
assert fb.render().contains("ret.i64 %v0")
assert kova_sdk.jit_next_tier(3, 100, 10, 50, 0, 1, 1, 3) == 4
```

### 8. Compile-Fail Negative Control (`compile_fail`)

```taut,compile_fail
import coro_kit

let bad = coro_kit.coro_align_up(-1, 8)
```

---

## Local Verification Commands

```bash
taut fmt --check diag verifykit testkit benchkit coro_kit cli_kit lsp_kit fmt_lint kova_kbc kova_sdk tests tools
taut check coro_kit/kernels.taut
taut test tests/unit_test.taut --backend kova
taut test tests/unit_test.taut --backend aot
taut build tools/check_pins/main.taut --backend kova --opt O2 -o build/check_pins && ./build/check_pins --self-test
taut build tools/lint_oop/main.taut --backend kova --opt O2 -o build/lint_oop && ./build/lint_oop
taut build tools/verify_lean4/main.taut --backend kova --opt O2 -o build/verify_lean4 && ./build/verify_lean4
taut build tools/doctest/main.taut --backend kova --opt O2 -o build/doctest && ./build/doctest
taut coverage tests/unit_test.taut --backend kova --max-unknown 0
```
