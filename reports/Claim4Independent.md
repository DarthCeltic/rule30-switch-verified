# Independent audit of Claim 4 (Rules 90, 150, 210, 30)

## Verdict

The local-rule comparison is correct only after stating its semantics and run-end convention.

* **Rules 90/150:** every west trace is compatible with every center trace, so the `1 bit/tick` statement is correct. This does **not** mean that west is free after fixing E1: the center equation determines it uniquely.
* **Rule 210:** on interior white-to-white ticks, `W1=E1` and `no-11` is a valid necessary condition. The Fibonacci count is an exact count for the existential E1/E2 **seam model**, hence a valid upper bound for full orbits. It is not an exact full-orbit count: `1001` is a full-orbit counterexample at length four. A stronger general parity upper bound is proved below.
* **Rule 30:** the white-run E1 ratchet and the seam count `w+1` are correct. Complete cones attain that count for all checked widths `1..8`; this lane does not claim a general proof that every seam word extends to an infinite orbit.
* **Ending-black runs:** if the last white tick produces `c=1`, the last west bit is complemented. Thus `no-11` need not hold for the observed Rule 210 W1 word itself, although the Fibonacci seam count is unchanged.

No conclusion here addresses or solves Wolfram's Q1.

## 1. Exact local equations

Wolfram numbering uses output bit `4*l+2*c+r`. Lean checks every neighborhood entry of

| Rule | Exact local rule |
|---|---|
| 90 | `F(l,c,r) = l XOR r` |
| 150 | `F(l,c,r) = l XOR c XOR r` |
| 210 | `F(l,c,r) = l XOR ((NOT c) AND r)` |
| 30 | `F(l,c,r) = l XOR (c OR r)` |

Write `w=W1(t)`, `e=E1(t)`, and `q=E2(t)`. On a white-center tick, **all four rules** have

```
c(t+1) = w XOR e.
```

Their east updates differ:

| Rule | E1 update on white-center tick | Possible `(e,e')` after quantifying q |
|---|---|---|
| 90 | `e' = q` | `00,01,10,11` |
| 150 | `e' = e XOR q` | `00,01,10,11` |
| 210 | `e' = (NOT e) AND q` | `00,01,10` |
| 30 | `e' = e OR q` | `00,01,11` |

Consequently, for `w` interior white-to-white ticks, the west word is exactly the E1 path. If the final tick instead produces black, the west word is that path with its last bit complemented. `flipLast` in `RuleCounts.lean` formalizes this operation and proves it injective.

The resulting exact **seam** counts are

| Rule(s) | Number of distinct seam W1 words |
|---|---:|
| 90, 150 | `2^w` |
| 210 | `fib(w+2)`, with `fib(0)=0`, `fib(1)=1` |
| 30 | `w+1` |

`RuleCounts.lean` proves these formulas for all `w`, proves exact path membership, and proves every generated list duplicate-free. These are not asserted to be exact infinite-orbit counts.

## 2. Rules 90/150 need no hidden east restriction

For Rule 90, given left and center traces `l,a`, the desired next center bit is realized by the right trace

```
r(t) = a(t+1) XOR l(t).
```

For Rule 150, use

```
r(t) = a(t+1) XOR l(t) XOR a(t).
```

`rule90_150_right_extension` checks these identities. Iterating them constructs E2, E3, ... from any prescribed E1 trace. For a center trace `c` and arbitrary west trace `w`, choose E1 by

```
Rule 90:  e(t) = c(t+1) XOR w(t)
Rule 150: e(t) = c(t+1) XOR w(t) XOR c(t).
```

Similarly, `all_rules_left_extension` gives the unique new left bit for every rule, so iteration constructs W2, W3, ... without another condition. Evaluating the constructed traces at time zero gives the initial row. This proves the full-orbit `2^w` statement for Rules 90/150, not merely its seam version.

If E1 is instead fixed, `white_center_determines_west` gives `w=c(t+1) XOR e` on white ticks. Thus “unconstrained” must mean variation over east initial states, not independence from a fixed east state.

## 3. Two Rule 210 counterexamples

### 3.1 The black endpoint changes the word set

For center `001`, Rule 210 admits W1=`11`: E1=`100`, E2=`00` satisfy the seam equations. A complete initial cone on positions `-2,-1,0,1,2` is

```
1 1 0 1 0
```

which evolves to rows `1 0 0` and `1` on positions `-1..1` and `0`; its center is `001` and W1 is `11`. The exact length-two ending-black set is `{00,01,11}`, whereas the interior no-11 set is `{00,01,10}`. Lean proves both exact existential characterizations and separately refutes W1=`10` at the black endpoint.

### 3.2 Fibonacci is not the exact full-orbit count

The interior word `1001` satisfies no-11, so it occurs in the seam model. It cannot occur in any full Rule 210 east orbit with white center. `rule210_gap_three_trace` proves the stronger local implication

```
E1(t)=1  ==>  E1(t+3)=0
```

using only the actual east updates through E4. Center equations on an interior white run give W1=E1, so `1001` is impossible. Independently, exhaustive enumeration of all `2^9=512` initial rows on the exact radius-four light cone finds the other seven no-11 words but not `1001`.

Thus the correct repair is: **Fibonacci is a seam-exact count and a full-orbit upper bound, not a full-orbit characterization.**

## 4. A general tighter Rule 210 bound: one temporal parity

Let `E0(t)=0` throughout the white run and `E1,E2,...` evolve by Rule 210. The following frontier lemma is the mechanism.

**Frontier lemma.** At time zero, suppose the east prefix through position `2m-1` alternates

```
1,0,1,0,...,1       (m >= 1),
```

and put `v = E2m(0) OR NOT E(2m+1)(0)`. Then

```
E1(s)=0 for 1 <= s <= 2m-1, and E1(2m)=v.
```

**Proof.** After one tick, direct evaluation of the alternating triples shows that positions `1..2m-1` are zero and position `2m` contains `v`. In particular, at the frontier,

```
F(1,x,y) = x OR NOT y.
```

Thereafter `F(0,0,v)=v` moves this value one cell left per tick, while `F(0,0,0)=0` preserves the zeros to its left. At time `2m-1`, position 2 contains `v` and E1 is zero; the next tick gives E1(2m)=v. ∎

If `v=0`, then the next two initial bits are forced to be `0,1`, extending the alternating prefix. Applying the lemma with `m+1` then also gives `E1(2m+1)=0`.

**Parity theorem.** If `E1(t)=1`, then `E1(t+2k+1)=0` for every `k>=0` for which those times lie in the white run.

**Proof.** Strong induction on `k`. The case `k=0` is `E1'=NOT E1 AND E2`. Assume the statement below `k`. If some even offset `2j`, `1<=j<=k`, has E1=1, apply the base case when `j=k`, or the induction hypothesis with gap `k-j` starting at `t+2j` when `j<k`. Otherwise every such even offset is zero. Starting with the one-bit alternating prefix `E1(t)=1`, the frontier lemma at each `m=1..k` and the condition `E1(t+2m)=0` force the next two initial east bits to be `0,1`. This builds the alternating prefix through position `2k+1`; the frontier lemma with `m=k+1` then gives `E1(t+2k+1)=0`. ∎

Hence all ones in a full-orbit E1 word have one temporal parity. There are exactly

```
P(w) = 2^ceil(w/2) + 2^floor(w/2) - 1
```

words with this property: take any subset of the even positions or any subset of the odd positions; only the all-zero word is counted twice. Therefore full Rule 210 west-word counts are at most `P(w)`, also after the ending-black last-bit flip. In particular their exponential growth is at most `1/2` bit per white tick, strictly below the seam value `log2(phi) ≈ 0.694241913631`.

**Scope:** the parity argument proves the upper bound, not that every parity word extends. Exhaustive complete cones prove equality with `P(w)` for every `w=1..8` in both endpoint conventions; no general sufficiency claim is made.

## 5. Complete finite-cone cross-check

`audit_rules.py` independently checks all 32 truth-table entries and directly enumerates initial E1/E2 traces. It compares direct seam enumeration with the transition-path model for every rule, both endpoint conventions, and `w=1..12`.

`audit_full_cones.py` enumerates every initial row on `[-w,w]`. This is exactly the light cone for center times `0..w` and W1 times `0..w-1`, so all east and west equations are included. For every rule, both endpoint conventions, and `w=1..8`, it establishes:

* Rules 90, 150, and 30: full-cone word sets equal their seam sets.
* Rule 210: full-cone word sets equal the parity-family set (with final flip for ending black), with counts

| w | Full Rule 210 | Fibonacci seam |
|---:|---:|---:|
| 1 | 2 | 2 |
| 2 | 3 | 3 |
| 3 | 5 | 5 |
| 4 | 7 | 8 |
| 5 | 11 | 13 |
| 6 | 15 | 21 |
| 7 | 23 | 34 |
| 8 | 31 | 55 |

## 6. Lean and reproducibility

`RuleComparison.lean` contains the Wolfram truth tables, white seam equations, existential transition characterizations, extension identities, exact length-two examples, and the E1-to-E1(t+3) obstruction. `RuleCounts.lean` contains exact path membership, duplicate-freeness, last-bit-flip injectivity, and the general seam count formulas. Every theorem has `#print axioms`; outputs contain only standard axioms (`propext`, `Classical.choice`, and/or `Quot.sound`), many theorems use none, and no `sorry` occurs.

Run all checks from this directory with:

```bash
bash verify.sh
```

The script rebuilds both Lean files, prints axiom audits, runs both Python enumerations, and rejects any `sorry`/`sorryAx` in Lean sources or outputs.
