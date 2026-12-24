# Portability and dependency report

## What was actually tested

The release proofs are compiled by `verify.sh` with **Lean 4.37.0** and the
Mathlib snapshot installed in this VM. Every module is rebuilt in dependency
order with `-DautoImplicit=false`; no cached `.olean` is accepted as evidence.
The two requested external toolchains were **not installed or run** here:

- Lean 4.35.0 + `Rule30PrizeKit`;
- Lean 4.33.1 + Prove2Me's pinned Mathlib.

Accordingly, the instructions below are exact integration steps and known
source deltas, not claims that those two versions have already compiled the
bundle. No API key or server submission was used.

One compatibility issue was found and fixed locally: `chop_map_range` now has
an explicit `{α : Type}` binder, as required by Prove2Me's `autoImplicit false`
setting. The proof uses `List.getLast?_eq_getLast`, rather than the newer
replacement name, to avoid unnecessarily requiring the current Lean name.
Deprecation warnings for names such as `if_pos` are not errors.

## Mathlib versus core Lean/Std

All release modules currently say `import Mathlib`, except the local dependency
imports `RuleCounts -> RuleComparison` and
`Claim3Wrapper -> Claim1, Claim2, Claim3, TighterBound, RuleCounts`.
Their mathematical dependency is not uniform:

| Modules | Substantive library dependencies |
|---|---|
| `Claim2`, `RuleComparison`, `Rule30Periodic` | Boolean/list arithmetic and kernel `decide`; close to core Lean, despite the convenient umbrella import |
| `Claim1`, `SeamAudit`, `RuleCounts`, most local audit modules | Lists, `Finset`, natural-number arithmetic, `omega`, and ordinary simplification |
| `Claim3`, `TighterBound`, `Claim3Wrapper` | Rational matrices and vectors, `Fin 2`, finite sums/products, `Finset`, casts, and Mathlib tactics (`norm_num`, `ring`, `linarith`, `fin_cases`, `exact_mod_cast`, and others) |
| `Claim3All`, the analytic tail of `Claim3`, `Q1SeedAudit`, `EntropyGap`, `Gap` | Real numbers, square roots, logarithms, topology/limits, and related Mathlib infrastructure |

`List`, `Bool`, `Nat`, `Int`, `Decidable`, and `Classical` are core Lean.
`Std`/Batteries can help with list lemmas, but it does **not** replace the
Mathlib matrix, finite-set, real-analysis, or tactic dependencies above. A
core-only port is therefore a rewrite, not an import-name substitution.

Both full external environments below include Mathlib. Thus no Mathlib-to-Std
rewrite is required merely to use the proofs there. The separate
`Rule30PrizeKit/lean/` catalog is different: its contribution rules require
plain core Lean. These modules do not become catalog-compatible without
rewriting the matrix/finite-set/analysis arguments and their tactic proofs.

## Standalone Lean 4.35.0 + Rule30PrizeKit

The official kit pins `leanprover/lean4:v4.35.0` and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679` (its `v4.35.0` tag).
Its submission rules explicitly permit Mathlib, Batteries, and Lean imports.
The official checker requires the standard axioms only and forbids `sorry`,
`native_decide`, `decide +native`, `bv_decide`, and new axioms.

Minimal integration for the tighter universal prefix theorem:

1. Copy `Claim1.lean`, `Claim2.lean`, `Claim3.lean`, `TighterBound.lean`,
   `RuleComparison.lean`, `RuleCounts.lean`, and `Claim3Wrapper.lean` into the
   kit root. Their existing import names then remain unchanged.
2. Add one `[[lean_lib]]` entry to `lakefile.toml` for each of those seven
   module names, so Lake builds them from the root. No proof-statement change
   is needed.
3. Use this `Rule30Submission.lean` as the partial-result wrapper:

   ```lean
   import Rule30PrizeKit
   import Claim3Wrapper

   namespace Rule30Submission

   theorem universal_W1_prefix_card_bound (c : ℕ → Bool) (N : ℕ) :
       ((Rule30Claim3.actualW1Prefixes c N).card : ℚ) ≤
         (100 / 37 : ℚ) * TightBound.rTightQ ^ N :=
     Rule30Claim3.universal_W1_prefix_card_bound c N

   end Rule30Submission
   ```

4. Build and check with the kit's own commands:

   ```sh
   lake build Rule30Submission
   lake env lean --run Check.lean Rule30Submission --claim partial \
     --headline Rule30Submission.universal_W1_prefix_card_bound
   ```

This is deliberately a **partial result**. It must not be named `problem1`,
and the audit does not claim Wolfram Rule 30 Problem 1 (Q1). Importing
`Rule30PrizeKit` supplies the official statements without restating them.

For all audit modules rather than just the wrapper, copy all `results/lean`
sources and add one library entry per module, preserving the dependency order
used by `verify.sh`.

## Lean 4.33.1 + Prove2Me

Prove2Me documents Lean `v4.33.1` with Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474` and elaboration with
`autoImplicit false`. Its local `lakefile.lean` sets that option explicitly.
The environment includes Mathlib, so the proof dependencies are available.
Whole-library `import Mathlib` is accepted Lean but Prove2Me warns that it is
slow and can approach a server timeout; targeted imports are an operational
optimization, not a mathematical requirement.

Minimal **local** build in a correctly pinned Prove2Me workspace:

1. Keep the existing `autoImplicit=false` package option. The source already
   contains the required explicit type binder.
2. Copy the seven wrapper dependencies into `Solutions/` and change only the
   two local import forms:
   - in `Solutions/RuleCounts.lean`, use `import Solutions.RuleComparison`;
   - in `Solutions/Claim3Wrapper.lean`, use
     `import Solutions.Claim1`, `import Solutions.Claim2`,
     `import Solutions.Claim3`, `import Solutions.TighterBound`, and
     `import Solutions.RuleCounts`.
3. Compile dependencies in this order, adding the workspace root to
   `LEAN_PATH`:

   ```sh
   for m in RuleComparison RuleCounts Claim1 Claim2 Claim3 TighterBound Claim3Wrapper; do
     LEAN_PATH=".:$LEAN_PATH" lake env lean -DautoImplicit=false \
       -o "Solutions/$m.olean" "Solutions/$m.lean"
   done
   ```

4. A local headline check can then use:

   ```lean
   import Solutions.Claim3Wrapper

   theorem solution (c : ℕ → Bool) (N : ℕ) :
       ((Rule30Claim3.actualW1Prefixes c N).card : ℚ) ≤
         (100 / 37 : ℚ) * TightBound.rTightQ ^ N :=
     Rule30Claim3.universal_W1_prefix_card_bound c N
   ```

For an actual Prove2Me submission, `theorem solution` must have the target's
exact formal statement. Local helper imports such as `Solutions.Claim3Wrapper`
are not automatically published server modules. Either inline the required
dependency closure or upload/publish the helper definitions first and import
their `Definitions.Def_*` names. Imported platform theorems must already be
proved; importing the target's own `Theorems.Thm_<target>` stub is forbidden.
These are module-packaging changes, not changes to the mathematical proofs.

## Primary environment references

- Wolfram Institute, [Rule30PrizeKit README](https://github.com/WolframInstitute/Rule30PrizeKit#readme),
  [`lean-toolchain`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean-toolchain),
  [`lake-manifest.json`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lake-manifest.json),
  and [submission/checker rules](https://github.com/WolframInstitute/Rule30PrizeKit#check-it-the-way-the-verifier-does).
- Prove2Me, [FAQ: pinned toolchains](https://prove2.me/faq),
  [`references/prove.md`](https://github.com/prove2me/prove2me_workspace/blob/main/references/prove.md),
  and [`references/lean-setup.md`](https://github.com/prove2me/prove2me_workspace/blob/main/references/lean-setup.md).

The live `GET /environments` response remains authoritative for any future
Prove2Me pin change; the 4.33.1 instructions here use the documented revision
above.
