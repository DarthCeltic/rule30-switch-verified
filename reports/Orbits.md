# d6 report: genuine bi-infinite Rule 30 configurations, periodic orbits, and finite-support obstructions

Member `m5`, direction `d6`. This work studies the actual global map on
`ℤ → Bool`, independently of the seam-only finite-cone audits and of the
projected `S1/S2` graph audit. It does not claim anything about Q1, nor does it
claim that the entropy bound excludes infinite-support survivors.

## 1. Formal setup and Lean artifact

Local rule and bi-infinite update:

```
F(l,c,r) = xor l (c || r)
(updateZ x) n = F (x (n-1)) (x n) (x (n+1)).
```

The compiled Lean file is `Rule30Orbits.lean` (zero `sorry`, no
`native_decide`). It contains 43 theorem/lemma declarations, each accompanied
by `#print axioms`. `lean Rule30Orbits.lean` exits 0; the captured output is
`lean_axioms.txt`. Only standard axioms appear (`propext`,
`Classical.choice`, `Quot.sound`; some lemmas depend on none or only
`propext`). `sorryAx` and reduction axioms are absent.

## 2. Exact classification of spatially fixed states

Lean theorem `fixed_point_dichotomy` together with `zero_fixed` and
`checker_fixed` proves:

> A bi-infinite row `x : ℤ → Bool` satisfies `updateZ x = x` iff it is either
> the all-zero row, or one of the two alternating checkerboards
> `checker a n = (if n % 2 = 0 then a else !a)`, `a : Bool`.

Proof route. If `x n = true`, then at `n` the rule reduces to `!x(n-1)`, so
`x(n-1)=false`; if `x n = false`, the rule reduces to `x(n-1) xor x(n+1)`, so
the two neighbors are equal. These local facts imply `x(n+2)=x(n)` for every
`n`, and that `x 0` and `x 1` cannot both be `true`. `Int.even_or_odd'`
then gives the two checkerboards or the all-zero row.

Consequence: for a constant-zero center column, both `W1 ≡ 0` (zero row) and
`W1 ≡ 1` (translated checkerboard with even sites zero) occur in genuine
bi-infinite orbits. Thus any constant-tail argument must retain both global
lifts; local seam data alone does not distinguish them.

## 3. Leftmost-1 march and exclusion of finite-support periodic survivors

A row is `Leftmost x n` if `x n = true` and `x m = false` for all `m < n`.
Lean proves:

* `update_leftmost`: `Leftmost x n → Leftmost (updateZ x) (n-1)`.
* `update_iterate_leftmost`: `Leftmost x n → Leftmost (updateZ^[t] x) (n-t)`.
* `exists_leftmost_of_leftBounded_nonzero`: a nonzero row vanishing below
  some left bound has a leftmost `1`.
* `periodic_leftBounded_eq_zero`: if `T>0`, `updateZ^[T] x = x`, and `x`
  vanishes sufficiently far to the left, then `x` is identically zero.
* `finiteSupport_periodic_eq_zero`: a periodic finite-support row is zero.
* `finiteSupport_left_front_unbounded`: if `x` is nonzero and has finite
  spatial support, then for every `M : ℤ` there is `t` and `n < M` with
  `(updateZ^[t] x) n = true`.

Thus the leftmost `1` of any nonzero finite-support row moves left one cell
per tick forever. No nonzero finite-support configuration is temporally
periodic, and none remains confined to a fixed finite spatial interval.
This removes the "finite-support survivor" case in Rule 30 itself; it does
not address the infinite-support case.

## 4. Explicit genuine period-3 / spatial-period-12 lifts

Two explicit row patterns of spatial period 12 are encoded in Lean as
`pat12a`, `pat12a'` (bits `x(0),...,x(11)`):

* `pat12a  = 000100111110`
* `pat12a' = 001001111100`

They are spatial translations of one and the same space-time orbit. Lean
proves `ring12_period3` / `ring12'_period3` (`updateZ^[3]` returns the row)
and exact all-time column formulas:

* `ring12_center_trace`, `ring12'_center_trace`:
  `c(t) = 1` iff `t % 3 = 2`, i.e. `c = (001)^∞`.
* `ring12_W1_trace`: for `pat12a`, `W1(t) = 0` iff `t % 3 = 0`, i.e.
  `W1 = (011)^∞`.
* `ring12'_W1_trace`: for `pat12a'`, `W1(t)=1` iff `t % 3 = 2`, i.e.
  `W1 = (001)^∞`.

Both are genuine two-sided spatial configurations lifted from `ZMod 12` to
`ℤ` (`liftMod`), not finite cones. At block times `t = 3m`, Lean
(`ring12_west7_in_SCC1`, `ring12_block_phase_repeat`) verifies their
nearest-to-farthest west states are respectively

```
0111110   and   0011111,
```

both in `SCC1_S2 = {0011000,0011111,0111001,0111110}`. Since the states are
period-3 in time, these block states stay in `SCC1_S2` forever. Their center
trace on `t=0..10` is `00100100100`, matching the S2 self-loop cone trace.
This shows the SCC1 branch of Claim 5 is realized by actual full bi-infinite
orbits and also shows that the same center word `(001)^∞` can come with at
least two different `W1` traces (`001` and `011`) depending on the spatial
alignment of the orbit.

## 5. Exhaustive temporal-period classification for periods T = 1..10

`temporal_orbits_check.py` builds the exact de Bruijn SFT for temporal period
`T`. A spatial column is a `T`-bit word. Vertices are consecutive column pairs
`(a,b)`, and `(a,b) → (b,c)` is an edge iff for all `t mod T`

```
b[t+1] = F(a[t], b[t], c[t]).
```

Given `a,b`, when `b[t]=1` this condition is independent of `c[t]` and forces
`b[t+1]=1-a[t]`; when `b[t]=0` it forces `c[t]=a[t] XOR b[t+1]`, with bits
`c[t]` at positions `b[t]=1` remaining free. This constructs all edges
exactly. Kosaraju SCCs are run by an iterative nonrecursive implementation.

For every `T = 1..10`, the script verifies:

1. every cyclic SCC is a simple directed cycle;
2. there is no directed path from one cyclic SCC to a different cyclic SCC;
3. every reconstructed cycle passes an independent local-rule replay.

A finite directed graph with properties 1–2 cannot contain a bi-infinite walk
using transient vertices: following forward from any visited vertex reaches a
cyclic SCC, following backward reaches a cyclic SCC, and a path between two
distinct cyclic SCCs is forbidden; leaving and returning would put the
vertices in one SCC. Hence every bi-infinite walk lies in a single simple
cycle, and every bi-infinite configuration of temporal period dividing `T`
is spatially periodic. In particular, temporal period 2 forces the row to be
fixed (only zero and the two checkerboards occur).

Compact cycle-size data (exact graph sizes and representatives are in
`temporal_orbits_summary.json`):

| T | cyclic SCC sizes |
|---:|---|
| 1 | 1, 2 |
| 2 | 1, 2 |
| 3 | 1, 2, 12 |
| 4 | 1, 2, 7, 7, 7, 7 |
| 5 | 1, 2, 5, 15, 25 |
| 6 | 1, 2, 12, 84 |
| 7 | 1, 2, 15 (×7) |
| 8 | 1, 2, 4, 4, 7, 7, 7, 7, 80 |
| 9 | 1, 2, 12, 15, 15, 15, 135 |
| 10 | 1, 2, 5, 15, 25, 30, 30, 90, 90, 155, 155 |

The only temporal-period-3 orbit beyond the zero and checkerboard cycles is
the spatial-period-12 orbit of Section 4; its one SFT cycle contains both
`W1` alignments. This classification is exhaustive only for `T ≤ 10`.

## 6. Ring cycle enumeration for spatial periods p = 1..20

The script also exhaustively enumerates all cycles of the Rule 30 map on
`p`-bit rings for `p=1..20` (functional graph traversal, no truncation).
Highlights:

| p | total cycles | nonzero cycles | cycle lengths |
|---:|---:|---:|---|
| 1 | 1 | 0 | 1 |
| 2 | 3 | 2 | 1 |
| 3 | 1 | 0 | 1 |
| 4 | 4 | 3 | 1, 8 |
| 5 | 2 | 1 | 1, 5 |
| 6 | 3 | 2 | 1 |
| 7 | 9 | 8 | 1, 4, 63 |
| 8 | 5 | 4 | 1, 8, 40 |
| 9 | 3 | 2 | 1, 72, 171 |
| 10 | 6 | 5 | 1, 5, 15 |
| 11 | 13 | 12 | 1, 17, 154 |
| 12 | 12 | 11 | 1, 3, 8, 102 |
| 13 | 5 | 4 | 1, 91, 247, 260, 832 |
| 14 | 18 | 17 | 1, 4, 14, 63, 84, 112, 133, 1428 |
| 15 | 31 | 30 | 1, 5, 7, 9, 30, 1455 |
| 16 | 9 | 8 | 1, 8, 40, 4144, 6016 |
| 17 | 7 | 6 | 1, 17, 136, 306, 867, 1632, 10846 |
| 18 | 18 | 17 | 1, 24, 72, 171, 186, 2844 |
| 19 | 5 | 4 | 1, 38, 133, 247, 3705 |
| 20 | 27 | 26 | 1, 5, 8, 15, 30, 68, 580, 1715, 3420, 6150 |

Search results inside this finite range:

* Cycles whose center trace is a phase of `(001)^∞`: only `p=12`,
  cycle length 3, with the two spatial alignments having `W1` period
  `001` and `011`. These are the same spacetime orbit as in Section 4.
* Cycles whose `W1` trace is any cyclic phase of `(011101)^∞` (period 6):
  none for `p ≤ 20`.

The second negative result is only a bounded search (`p≤20`, plus
`T≤10` in Section 5); it is not a proof that an infinite non-spatially-periodic
orbit could not have `W1=(011101)^∞`.

## 7. Assessment / remaining gaps

* The finite-support periodic survivor is rigorously excluded, and its left
  front is proved to march left forever. Infinite-support survivors are not
  excluded by this direction.
* Claim 5's SCC1 branch is explicitly realizable by genuine bi-infinite
  Rule 30 orbits (`pat12a`, `pat12a'`), and a periodic orbit with center
  `(001)^∞` need not have a unique `W1` trace unless its full orbit/phase is
  fixed.
* No counterexample to Claim 5's alleged SCC2 forcing was found in temporal
  periods `T≤10` or spatial periods `p≤20`; those finite absences do not
  refute or prove the infinite statement. The projected SCC graph analysis is
  handled separately by d3.
* The temporal-SFT exhaustive classification stops at `T=10`. It is an exact
  finite classification for those periods, not a theorem for all temporal
  periods or for nonperiodic space-time configurations.
* None of these results resolves Q1 or shows that `<0.44` bits/tick excludes a
  singleton/measure-zero survivor without an additional global
  matching/impedance theorem.
