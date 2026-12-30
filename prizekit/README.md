# Rule 30 proofs with MathCase

[**MathCase on GitHub**](https://github.com/DarthCeltic/MathCase) · [Project site](https://darthceltic.github.io/mathcase/) · [Rule30PrizeKit PR #910](https://github.com/WolframInstitute/Rule30PrizeKit/pull/910) · [Replay results](checks.json)

**How far can a short pattern determine what comes next?** Start Rule 30 with one black cell and watch the center. Problem 1 asks whether this column can ever settle into a repeating pattern forever. These files exclude particular repeating patterns, identify exactly when a simpler model first gives the wrong answer, and describe some of the behaviors a proof still has to handle. Problem 1 remains open in this work.

Ryan Gurganious directed the work with [MathCase](https://github.com/DarthCeltic/MathCase). OpenAI Codex wrote the Lean proofs under his direction. Each chapter compiles separately with Lean 4.35.0. These are partial results and worked examples. The counts below measure what the checker replayed. They carry no claim that every statement is new or independently reviewed.

## Start here

### One trigger, two bounds

Read a black cell as 1 and a white cell as 0. Consider a proposed repeating block

```text
0110000  ·  s more zeros  ·  f arbitrary bits
```

[PR #910, revision dc92e5a1](https://github.com/WolframInstitute/Rule30PrizeKit/pull/910/commits/dc92e5a110e36abbb90cbdfaf5d97b80df1d6008) covers **every filler length**, every column and any starting row with a leftmost black cell. Its sufficient value of s is 54 for 27 free bits and 21 for seven. The four zeros already inside the trigger count separately.

[Rule30TwoVisits.lean](Rule30TwoVisits.lean#L135) takes a narrower question. For the single-cell center and exactly seven free bits, **19 extra zeros suffice**. A period would replay the very same seven bits on the next visit. The proof carries the surviving ten-cell eastern strips from the first visit into the second. From then on, the eastern neighbor agrees on the white phases. The masked form of Jen’s theorem rules that out. This is an exclusion of eventual repetition, not a ban on seeing the block once. Neither threshold is claimed to be optimal.

### A useful failure of approximation

[Hybrid.lean](Hybrid.lean) replaces Rule 30 strictly west of position −r with Rule 90, keeping the single black starting cell. `Mirror.first_difference` proves the center is correct up to, but excluding, tick **2r + 4**, and wrong exactly then. Both dates in a comparison must lie before this cutoff for agreement to transfer automatically.

For instance, compare center readings four ticks apart starting at tick four. Record the later date in the first unequal pair. [`Transfer.illustrative`](Hybrid.lean#L1005) proves the following values.

| Western depth r | First wrong center tick | First unequal pair, later date | What the model reports |
| ---: | ---: | ---: | --- |
| 3 | 10 | 10 | Reports a difference too early |
| 4 | 12 | 13 | Misses the real difference at 12 |
| 5 | 14 | 12 | Certifies the difference |
| 6 | 16 | 12 | Certifies the same difference |

The actual later date is 12. The separate `Control.counterfamily` uses a modified Rule 90 system to show why even proving nonperiodicity for each finite approximation can fail to prove nonperiodicity of the limit. The control does not describe the Rule 30 center.

## A guide to the remaining proofs

| Chapter | Where to look | What you can conclude |
| --- | --- | --- |
| [White runs](WhiteRuns.lean#L473) | `RunClass.finisher`, `every_drop` | At a black-to-white transition, compare the length of the black stretch to the west with an eastern delay. The delay is the eastern stretch length plus the bit beyond its first white cell. The eastern neighbor is black on the final white tick exactly when this delay is shorter. |
| [Five-cell seeds](Seeds.lean#L164) | `SeedRead.six`, `third` | Six initial pictures reproduce the single-dot center directly or with a time shift. A separate Boolean identity describes which outside inputs can change the third tick. |
| [Western echoes](Echoes.lean#L877) | `Align.problem1_iff`, `Handoff.two_step` | The center must reconcile two reconstructions. The mismatch condition here is equivalent to Problem 1. The equations alone do not force it. |
| [Grouped discrepancies](Grouped.lean#L316) | `DotMarks.persistent_register` | Under a hypothetical period, discrepancies of the two-cell eastern observation can be grouped by phase and direction across many delays. The witnesses may occur at different dates. |

The chapters build on the kit’s results on masked Jen, finite strips, and the alternating western boundary. For related methods see [Rule 90 west](https://github.com/WolframInstitute/Rule30PrizeKit/pull/898), [PairEcho](https://github.com/WolframInstitute/Rule30PrizeKit/pull/901), [PairWindow](https://github.com/WolframInstitute/Rule30PrizeKit/pull/906), and the kit’s `Rule30LiftedShortSeeds.orbit_A`. The [original audit](../AUDIT.md) in this repository has its own Mathlib setup.

## Reproduce the checks

Use Python 3.11 or later, Git and Lean 4.35.0 with `leanchecker`. From this directory, in a shell with Elan installed, use a clean kit checkout. The source pin is the base of the linked revision. The six chapters need no code from the PR branch.

```sh
git clone https://github.com/WolframInstitute/Rule30PrizeKit.git kit
git -C kit checkout --detach f954af90b0d011dcee9c77b00eef9c0fe4dda52a
(
  cd kit/lean
  lake build Ruliology.CellularAutomata.Rule30Prize \
    Ruliology.CellularAutomata.Rule30StratifiedStripCertificates \
    Ruliology.CellularAutomata.Rule30FiniteBlackRuns \
    Ruliology.CellularAutomata.Rule30MaskedJen
)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
python3 verify.py kit --lean "$(elan which lean)"
```

Add `--only Hybrid` for a single chapter, or `--tmp` followed by an existing directory to choose where temporary builds go. Use unchanged LF files for the source checks. The script checks hashes for the checker and 22 kit source files. It compiles each chapter in a temporary directory, replays it through `leanchecker`, then asks the kit’s `Check.lean --claim partial` to check the listed theorems. It fails on new axioms, source changes or differences from the recorded results.

| Chapter | Public theorem statements checked | Constants replayed |
| --- | ---: | ---: |
| Hybrid | 73 | 475 |
| Seeds | 10 | 70 |
| WhiteRuns | 25 | 233 |
| Grouped | 26 | 155 |
| Echoes | 140 | 659 |
| Rule30TwoVisits | 17 | 57 |
| **Total** | **291** | **1,649** |

The [receipt](checks.json) lists the exact theorem names, hashes and counts. The kit accepted the partial claims with standard axioms only. None of the three official prize targets is claimed.
