# m3 / direction d8: Direct Q1 seed-orbit study

## Scope

This report studies the actual Rule 30 spacetime obtained from the single black
cell seed `(t,x)=(0,0)` on `Z`, i.e. `X : N → Z → Bool` with

```
X 0 i = (i = 0)
X (t+1) i = F (X t (i-1)) (X t i) (X t (i+1)),   F l c r = xor l (c || r)
```

This is the orbit whose center column `c(t)=X t 0` is the subject of Wolfram's
Rule 30 Problem 1 (Q1). **No claim here solves Q1.** All computational results
below are finite-prefix statements; all Lean theorems are about finite prefixes,
light-cone structure, boundary diagonals, or general limits of finite-prefix
arguments. Nothing establishes a limit density for `c(t)`.

## Deliverables

- `Q1SeedAudit.lean` — Lean 4 + Mathlib development, zero `sorry`, no
  `native_decide`, and `#print axioms` on every one of its 41 theorems. All
  reported axiom sets are subsets of `[propext, Classical.choice, Quot.sound]`
  (a few rule-only theorems use only `propext`, and `D_one_zero` uses none).
- `q1_audit.py` — exact bitset Rule 30 evolution and center-column statistics.
- `q1_extras.py` — OEIS cross-check, random baselines, partial sums, W1/E1 stats.
- `q1_diagonals.py` — boundary diagonal recurrence check and period table.
- Data/JSON: `q1_center_1048576.txt`, `q1_center_262144.txt`,
  `q1_stats_1048576.json`, `q1_stats_262144.json`, `q1_extras.json`,
  `q1_diagonals.json`, `q1_oeis_A051023_100001terms.txt`.
- `test_*.lean`, `tmp_*.lean`, `chk*.lean` were scratch files and are removed.

Reproduce:

```bash
python3 q1_audit.py 1048576      # ~150 s; exact bitset evolution + stats
python3 q1_extras.py             # ~10 s; OEIS validation, baselines, W1/E1
python3 q1_diagonals.py          # <1 s; diagonal recurrences and periods
lean Q1SeedAudit.lean            # ~4 s; all proofs + #print axioms
```

## Certified Lean results

All theorem names are in namespace `Rule30Seed` in `Q1SeedAudit.lean`.

### 1. Light-cone and boundary structure of the seed spacetime

- `X_pos_gt`, `X_neg_lt`: `X t i = false` whenever `i > t` or `i < -t`
  (finite propagation speed from the single seed).
- `X_right_edge`: `X t t = true` for every `t`.
- `X_left_edge`: `X t (-t) = true` for every `t`.
  Thus both extreme cells of the light-cone boundary are permanently black
  (`true`), even though the interior is not trivial.

### 2. Exact boundary-diagonal recurrences

Define `R d t = X t (t-d)` (right-moving diagonal) and `D d t = X t (-t+d)`
(left-moving diagonal). Lean proves:

- `R_zero`: `R 0 t = true`.
- `R_one_step`: `R 1 (t+1) = ! R 1 t` (period 2).
- `R_step (d ≥ 2)`:
  `R d (t+1) = F (R d t) (R (d-1) t) (R (d-2) t)`.
- `D_zero`: `D 0 t = true`.
- `D_one_zero`: `D 1 0 = false`; `D_one_step`: `D 1 (t+1) = true`.
- `D_step (d ≥ 2)`:
  `D d (t+1) = F (D (d-2) t) (D (d-1) t) (D d t)`.

### 3. Eventual periodicity of every boundary diagonal

- `finite_eventually_periodic`: any self-map `f : α → α` of a finite decidable
  type has an eventually periodic orbit at every point (pigeonhole via
  `Fintype.exists_ne_map_eq_of_card_lt`).
- `stateR_succ`, `stateR_eq_iterate`, `R_eventually_periodic`: for every fixed
  `d`, the sequence `t ↦ R d t` is eventually periodic.
- `stateL_succ`, `stateL_eq_iterate`, `D_eventually_periodic`: likewise for
  `t ↦ D d t`.
- Explicit kernel-checked pure periods for right diagonals (`stateR_period_of_iterate`):
  `R 0` period 1, `R 1` period 2, `R 3` period 4, `R 4` period 8,
  `R 6` period 16, `R 8` period 32 (`R_period_1_1`, `R_period_2_2`,
  `R_period_3_4`, `R_period_4_8`, `R_period_6_16`, `R_period_8_32`).

`q1_diagonals.py` confirms the recurrences on all 12,600 checked `(d,t)`
records for `0 ≤ d ≤ 20`, `0 ≤ t < 300`, and computes exact cycle data via
state bitmasks for `d ≤ 24`:

- Right diagonals are **purely periodic from t=0**; observed periods for
  `d = 0..24` are powers of two:
  `1,2,2,4,8,8,16,32,32,64,64,64,64,64,64,128,256,256,256,256,256,256,256,256,512`.
  A short induction explains the power-of-two shape (not Lean-formalized):
  if `R_{d-1}` and `R_{d-2}` have periods dividing `P` (a power of two), then
  `g(t)=R_{d-1}(t) ∨ R_{d-2}(t)` has period `P`; the recurrence
  `R_d(t+1)=R_d(t) ⊕ g(t)` telescopes to `R_d(t+P)=R_d(t) ⊕ S` with
  `S = ⊕_{i=0}^{P-1} g(t+i)` independent of `t`, hence
  `R_d(t+2P)=R_d(t)`. Since `R_d(0)=false` for `d≥1`, this gives pure
  periodicity from time 0.
- Left diagonals are eventually periodic; for `d=0..24`, preperiod/period pairs
  are in `q1_diagonals.json` (periods 1,2 for small `d`; for `d≥8`, preperiod
  grows and period is 4 through `d=24`).

Interpretation: the outer boundary fringe of the seed spacetime is regular and
eventually periodic, but this concerns moving diagonals at distance `d` from
the light-cone edge, not the fixed vertical center line `x=0`.

### 4. Certified exact simulation of the center column

`stepMask n = (n <<< 1) ^^^ (n ||| (n >>> 1))` is the bitmask Rule 30 step.
Lean proves:

- `iterMask_succ`, `stepMask_testBit_succ`: bit-level implementation of `F`.
- `one_shiftLeft_testBit`: the seed mask `1 <<< T` has bit `T` set only.
- `iterMask_testBit_window`: for `t ≤ i` and `i+t ≤ 2T`, the bitmask bit at
  index `i` equals `X t (i-T)`.
- `center_eq_X`: `(iterMask t (1 <<< T)).testBit T = X t 0` for every `t ≤ T`.
- `centerPrefix_eq_X`: the executable `centerPrefix T` equals
  `List.ofFn (fun t : Fin T => X t.val 0)`.
- `centerPrefix_256_eq` and `centerPrefix_512_eq`: kernel `decide` checks of the
  first 256 and 512 center bits against the literal strings
  `11011100110001011001001110101110011101010110000110010101101010111111000011110001010111000001001011000111000110110110100000001000...`
- `X_center_prefix_256_eq`, `X_center_prefix_512_eq`: the same equality stated
  directly for the conceptual spacetime `X`.

External validation: the first 100,001 computed center bits match the
OEIS A051023 b-file exactly (`q1_extras.json`,
`oeis_A051023_first_100001_match = true`). A second independent `List Bool`
implementation agrees on the first 256 steps (checked in `q1_audit.py`). We
computed the exact center column through `T = 1,048,576` in ~150 s using
Python big-integer bitplanes.

### 5. Finite prefixes cannot decide density

`avg a M` is the mean of the first `M` bits. `extendTail N w b` extends a
length-`N` word `w` by the constant bit `b`. Lean proves:

- `extendTail_prefix`, `extendTail_false_tail`, `extendTail_true_tail`.
- `avg_eventually_false`: if `a i = false` for all `i ≥ N` then
  `avg a → 0`.
- `avg_eventually_true`: if `a i = true` for all `i ≥ N` then `avg a → 1`.
- `finite_prefix_density_ambiguous`: for every finite `w` of length `N`, its
  two constant-tail extensions agree on all `i < N` but have natural densities
  `0` and `1`.

This is a precise formal statement that no finite computation on a prefix can
settle a limit-density question: any finite prefix is consistent with two
different limiting densities. The 1,048,576-bit statistics below are therefore
empirical evidence, not a proof of Q1.

## Empirical center-column statistics (`T = 1,048,576`)

- Ones: `524,976 / 1,048,576 = 32811/65536 = 0.5006561279296875`.
  Deviation from `1/2`: `43/65536 ≈ 0.0006561`; iid z-score `1.34375`.
- Longest zero run: `19`; longest one run: `22`.
  Run counts: 262,429 zero runs (mean length `1.9952`) and 262,430 one runs
  (mean `2.0004`); histograms closely geometric with ratio ~`1/2`.
- Partial-sum discrepancy `S_m = 2·(#ones in first m) − m`:
  final `1376`, maximum `1744`, minimum `−257`, range `2001` (scale
  `sqrt(2T/π) ≈ 817`; range of order `sqrt(T)` as expected for a fair walk).
- Autocorrelation (Rademacher ±1) lags 1..32:
  max `|ρ| = 0.0020655` at some lag in 1..32 (`|z| = 2.115`); max over lags
  1..16 is `0.0017594` (`|z| = 1.80`).
- Non-overlapping k-bit block chi-square (`H0`: fair iid), `T = 1,048,576`:

| k | df | chi2 | p-value |
|---:|---:|---:|---:|
| 1 | 1 | 1.81 | 0.179 |
| 2 | 3 | 3.21 | 0.361 |
| 3 | 7 | 14.23 | 0.047 |
| 4 | 15 | 23.10 | 0.082 |
| 5 | 31 | 39.11 | 0.150 |
| 6 | 63 | 70.94 | 0.230 |
| 7 | 127 | 125.64 | 0.518 |

All 128 seven-bit words occur (`min = 1079`, `max = 1269`).
- No period `p ≤ 4096` occurs in the 1,048,576-bit prefix (finite check); the
  prefix is not constant near the end (longest constant suffix length 1).
- Random baselines (60 independent fair-coin sequences of the same length,
  seed 12345): observed density deviation lies inside the baseline range
  `[-0.00152, 0.00090]`; longest runs 19 and 22 lie near baseline median/p95;
  `chi2(k=6)=70.94` lies between baseline p50 `62.7` and p95 `83.1`;
  max lags-1..16 autocorrelation `0.00176` lies below baseline p50 `0.00195`.
  At `T=262,144` the density was `0.501209` (`z=1.24`); the small `k=3`
  chi-square p-value `0.004` at that scale does not persist at `T=1,048,576`
  (`p=0.047`, not significant across 7 tests).

### West/east seam sequences of the actual seed orbit (`T = 262,144`)

The fixed-position sequences `W1(t)=X t (-1)` and `E1(t)=X t 1` along the
actual seed orbit also look statistically indistinguishable from fair coin at
this scale:

- `W1`: density `0.499813` (`z = −0.19`), longest runs 20/17, block chi-square
  p-values `0.85, 0.53, 0.16, 0.70, 0.94, 0.57, 0.83` for k=1..7, max
  autocorrelation `|z| = 1.87`.
- `E1`: density `0.499691` (`z = −0.32`), longest runs 19/19, block chi-square
  p-values `0.75, 0.12, 0.32, 0.08, 0.97, 0.34, 0.58`, max
  autocorrelation `|z| = 2.14`.
- Conditional frequencies are all near `1/2`:
  `P(W1=1|c=0)=0.50041`, `P(W1=1|c=1)=0.49922`,
  `P(E1=1|c=0)=0.49978`, `P(E1=1|c=1)=0.49960`,
  `P(c(t+1)=1|c(t)=0)=0.50164`, `P(c(t+1)=1|c(t)=1)=0.50078`.

These are finite-orbit observations only; they neither prove normality nor
address the measure-zero/singleton possibility in Q1.

## Relation to the audit's claims 1–5

- The Q1 seed orbit's center column is **not** the periodic center
  `(001)^∞` of Claim 5. No period ≤ 4096 occurs in our 1,048,576-bit sample
  and the center is not eventually constant there. Claim 5's SCC analysis
  concerns different two-sided spacetimes with a prescribed periodic center,
  not the seed orbit.
- The boundary-diagonal theorem gives an exact structural statement about the
  seed orbit that is independent of the seam-prefix counting audited by other
  directions: all fixed-distance moving diagonals are eventually periodic.
- The finite-prefix ambiguity theorem formalizes the general caution behind
  the "entropy < 0.44 bits/tick does not exclude a measure-zero survivor"
  issue from a different angle: any finite prefix is compatible with
  eventually-free and eventually-all-one tails, so finite verification alone
  cannot settle asymptotic center-column questions.

## Limitations

- The 1,048,576-bit run took ~150 s in Python big-integer bitplanes; it is
  exact, and its first 100,001 bits are checked against OEIS A051023, but it is
  still a finite computation.
- Statistical baselines use 60 random sequences of length 1,048,576; p-values
  are descriptive, not a proof of randomness. Overlapping block counts are
  also saved in `q1_stats_1048576.json` but the table above uses non-overlapping
  blocks.
- The power-of-two pure-period observation for right diagonals is proved in
  Lean only in the eventual-periodicity form for all `d`, and explicitly for
  the listed small `d`; the general pure-period induction is given in prose
  above and checked numerically for `d ≤ 24`.
