# Independent 3-Kernel Verification Report — JSP-000256 (Exact Commit `cfb5b3c451a0`)

This report records independent multi-kernel verification of **exact, unmodified Proof Commit A** (`cfb5b3c451a0b8474b04ca1e1284ced4911eea20`, PR #1 server-signed merge `0cc60e58b767c1f3eb68912064dc9070f3c124fe` with identical tree, born-immutable release `v1.0.0-proof`, Lean `v4.36.0`, `JSP-000256` / Erdős Problem #305).

- **Proof Commit A**: `cfb5b3c451a0b8474b04ca1e1284ced4911eea20`
- **Exporter**: `lean4export` `3.1.0` (`leanexport`) built on `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Export format**: `3.1.0` NDJSON target-scoped export (`Solution verification.SemanticBridge -- Erdos305.erdos_305 JSP000256.Bridge.fc_erdos_305_bridge JSP000256.erdos_305_proof`, **3/3** target and bridge declarations present)
- **Export artifact**: `231,520,387` bytes (`4,334,597` lines, `33,258` declarations), deterministic SHA-256 `525438920e9b12da8ca516c42a24186c1defa31cd8d3d065938a9a80733cca0b` (verified identical across repeated exports), exported in `9s`
- **All axioms in export**: `['Classical.choice', 'Quot.sound', 'propext']`
- **Kernel 1 (`Lean v4.36.0` + `leanchecker` + `Kernel.Environment.replay`)**: **PASS** — `lake env lean --trust=0 -DwarningAsError=true` exit `0` (`0` warnings) on all **7/7** non-Challenge `.lean` files; per-leaf `leanchecker` exit `0` on all **6/6** leaf modules (`JSP000256.Primes` `3.19s` / `6,236,572 KB`, `JSP000256.Smooth` `3.14s` / `6,237,308 KB`, `JSP000256.Fourier` `3.68s` / `6,337,320 KB`, `JSP000256.Main` `2.84s` / `6,256,604 KB`, `verification.SemanticBridge` `2.59s` / `6,221,428 KB`, `Solution` `2.66s` / `6,223,384 KB`); `Kernel.Environment.replay` (`trustLevel := 0`) `REPLAY_OK` on `JSP000256`, `verification.SemanticBridge`, and `Solution` (`constants=0 checked=true`). Umbrella `JSP000256.lean` declares zero constants (only `public import JSP000256.Main`) and passes `--trust=0 -DwarningAsError=true`, so `leanchecker` is invoked per leaf module.
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** — exit `0`, **`8.66s`**, peak RSS **`1,011,072 KB` (~987 MiB)**, **`con-ron: accepted 33254 declarations (--verified)`**.
- **Kernel 3 (`nanoda_bin 0.4.17`)**: **PASS** — exit `0`, **`12.01s`**, peak RSS **`345,216 KB` (~337 MiB)**, **`Checked 34892 declarations with no typechecker errors`** (`nat_extension: true`, `string_extension: true`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`).

## Verified Declarations (3/3 Present in Export)

1. `Erdos305.erdos_305`
2. `JSP000256.Bridge.fc_erdos_305_bridge`
3. `JSP000256.erdos_305_proof`

## Raw External Kernel Outputs

```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 33254 declarations (--verified)
con_ron_time=8.66s rss=1011072KB
```

```text
Checked 34892 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
nanoda_time=12.01s rss=345216KB
```
