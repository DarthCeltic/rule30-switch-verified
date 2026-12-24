# Audit: low west-prefix entropy does not imply nonexistence

## Scope and verdict

This note audits only the global inference from prefix counting to existence or
nonexistence of an infinite compatible west orbit. It assumes no seam or matrix
claim and gives no Rule 30 orbit. In particular, **it does not solve or claim to
solve Wolfram's Rule 30 Problem 1 (Q1)**.

The verdict is unconditional as a matter of logic:

> An upper bound `|W_N(c)| <= C a^N`, even with `1 < a < 2`, or even a bound on
> all joint center-west prefixes, cannot by itself imply `W_infinity(c) = {}`.
> It can imply measure-zero or entropy statements, but a singleton survivor and
> infinite compact systems of finite-support survivors satisfy the same bounds.

The accompanying Lean file proves explicit counterexamples to that inference.
They are abstract symbolic systems, not asserted Rule 30 counterexamples.

## 1. Definitions

For a center `c`, let `W_N(c)` be the length-`N` west words obtained from
compatible infinite west sequences (or, more generally, from `N`-local
compatible cones). Let `W_infinity(c)` be the set of infinite compatible west
sequences. Every infinite survivor restricts to a word in every `W_N(c)`.

The useful quantitative consequence of the proposed scale `a = 339/250` is

```
    |W_N(c)| <= C a^N,       a/2 = 339/500 < 1.                    (F)
```

No positive lower bound follows from (F). In particular, the possibilities
`|W_N(c)| = 1` for every `N` and `W_infinity(c) != {}` satisfy it exactly.

For local finite-alphabet constraints there is also a compactness/Koenig-tree
point. If finite prefix sets are nonempty and restriction-closed, an infinite
finitely branching tree has an infinite path. Making the branches sparser, even
to one branch per length, does not contradict this; it can make the path unique.

## 2. Joint zero entropy with a survivor

The Lean relation `FixedPairCompat` says that both the center and west sequence
are identically white. This is a finite-type condition. Its infinite compatible
pair exists (`fixedPair_survivor`). Nevertheless its **joint** length-`N`
projection contains only the pair of all-white words:

```
    |J_N| = 1                                               (all N).
```

This is proved by `fixedPair_jointPrefixSet` and
`fixedPair_joint_prefix_ncard`. The packaged theorem is

```
joint_low_growth_does_not_imply_no_survivor :
  exists R, (exists c w, R c w) and
            (forall N, (jointPrefixSet R N).ncard = 1).
```

Thus even replacing the fiberwise claim by a much stronger joint zero-entropy
hypothesis does not create a nonexistence theorem.

A second relation, `SingletonCompat`, leaves the center arbitrary and requires
only the west sequence to be all white. For every center it has a survivor and
exactly one west prefix at every length. The theorem
`singleton_prefix_below_claimed_scale` verifies the exact rational bound

```
    |W_N(c)| = 1 <= (339/250)^N.
```

So this is not an artifact of taking a smaller exponential base than the one in
Claim 3.

## 3. A compact zero-entropy finite-support example

Let `X` consist of two-sided binary sequences having **at most one** black cell:

```
    X = {0^infinity} union {delta_k : k in Z},
```

where `delta_k` is black only at `k`. Every `delta_k` has finite support.
`X` is translation invariant, closed in the product topology, and compact.
These facts are formalized as `atMostOne_shift`, `isClosed_atMostOne`, and
`isCompact_atMostOne`; `infinite_oneParticle_survivors` proves that `X` is
infinite.

A length-`N` word extends to a point of `X` iff it is all white or has one black
cell at one of its `N` positions. Hence

```
    |W_N| = N + 1.                                             (1)
```

Lean proves both the exact extension statement (`oneParticle_prefixSet`) and
the exact count (`oneParticle_prefix_ncard`), using the explicit equivalence
`Option (Fin N)` with the finite prefix type. Consequently the topological
entropy is

```
    lim_N log2(N+1)/N = 0.
```

It also satisfies the very same claimed exponential scale with `C = 2`:

```
    N + 1 <= 2 (339/250)^N                                   (2)
```

for **every** `N >= 0`. For an exact proof, put `a = 339/250` and
`b_N = (N+1)/a^N`. For `N >= 2`,

```
    b_(N+1)/b_N = (N+2)/(a(N+1)) <= 4/(3a) = 1000/1017 < 1.
```

The tail is decreasing, and

```
    b_0 = 1 < 2,
    b_1 = 500/339 < 2,
    b_2 = 187500/114921 < 2.
```

This proves (2). The Python checker verifies it with exact rational arithmetic
through `N = 200`, in addition to exhaustive prefix/extension checks through
`N = 12`.

Therefore zero entropy, polynomial prefix growth, compactness, translation
invariance, and the proposed exponential upper scale all coexist with infinitely
many finite-support infinite survivors.

## 4. What the counting bounds *do* imply

### 4.1 Fixed center, random west: measure zero, not empty

Under fair independent Bernoulli bits for `W`, each length-`N` cylinder has
probability `2^-N`. If (F) holds for a fixed center `c`, then

```
    Pr(W in W_infinity(c))
      <= |W_N(c)| / 2^N
      <= C (a/2)^N -> 0.
```

So a valid uniform fiber bound would prove that the compatible west set has
measure zero for every fixed center. That is a genuine conclusion, but it is
weaker than emptiness. The all-white singleton and every `delta_k` above are
precisely measure-zero survivors.

For the one-particle example, every allowed prefix extends globally, so the
projection mass is exactly `(N+1)/2^N`. Lean proves
`oneParticle_fair_mass_tendsto_zero`:

```
    ((N : Real) + 1) / 2^N -> 0.
```

Together with the exact extension theorem, this gives the measure-zero argument
without any topological-entropy theorem.

### 4.2 Fiberwise and joint bounds are different

If the center is arbitrary and the one-particle condition is imposed only on
`W`, each center fiber has `N+1` prefixes, but the joint language has

```
    |J_N| = 2^N (N+1),                                         (3)
```

and every center prefix has a witness. Thus a fiberwise `O(a^N)` bound does not
imply a joint `O(a^N)` bound or any almost-every-center exclusion.

Conversely, suppose one actually proves a **joint** bound
`|J_N| <= C a^N` with `a < 2`. Let `S_N` be the projection of `J_N` onto center
words. Then `|S_N| <= |J_N|`. For a fair-Bernoulli random center `C`,

```
    Pr(there is an infinite compatible W)
      <= |S_N|/2^N <= C (a/2)^N -> 0.                          (4)
```

This yields an almost-every-center statement under the relevant finite-horizon
semantics. It still yields no pointwise statement for `(001)^infinity` or any
other preselected center. The fixed-pair example has `|J_N| = 1` and a survivor,
so its center belongs to the measure-zero exceptional set. In short:

| hypothesis | valid consequence | not implied |
|---|---|---|
| fiber bound for each fixed `c` | compatible `W` has measure zero for fixed `c` | no `W` survivor; no almost-every-center statement |
| joint bound with base `< 2` | almost every center has no compatible infinite `W`, via (4) | exclusion of a named center |
| either bound plus an empty finite fiber at some `N` | no survivor for that fiber | — |

## 5. The remaining Rule 30 gap / required impedance matching

Even if the seam laws, matrices, partial-block accounting, and
`O((339/250)^N)` estimate are all correct, an additional Rule-30-specific step
is needed to exclude a survivor for a named center such as `(001)^infinity`.
Any of the following forms would close a real gap:

1. **Finite obstruction:** prove `W_N(c*) = {}` for some explicit finite `N`.
   An exponential upper bound greater than or equal to one cannot do this.
2. **Sideways impedance matching / amplification:** show that one hypothesized
   survivor forces at least `K b^N` coherent joint cones or orbits with `b > a`,
   by varying and matching east/west side data. This would contradict the
   counting bound. Independent one-block witnesses are not enough: the outer
   data must agree on overlaps and extend coherently.
3. **Exceptional-set exclusion:** prove separately that `c*` cannot belong to
   the measure-zero exceptional set left by (4), using periodicity, explicit
   dynamics, or an invariant measure for which `c*` is not negligible.

The source `GENERALIZATION.md` states the same finite/infinite distinction for
its S2 calculation: its eight-vertex, fourteen-edge graph has cyclic SCCs and a
verified self-loop witness, but that witness is one three-block cone, not an
infinite ray or finite-support survivor. Its independently existential edge
witnesses therefore do not supply item 2. The JSON identifies itself as a
`finite subgoal-selection diagnostic only`; nothing in this audit converts those
projected cycles into a Rule 30 theorem in either direction.

## 6. Verification artifacts

- `EntropyGap.lean`: compiled with Lean `4.37.0` and Mathlib using
  `lean EntropyGap.lean`; no `sorry`, `admit`, or new axioms.
- `lean-build.log`: `#print axioms` output for **every** theorem. Dependencies
  are only the standard `propext`, `Classical.choice`, and `Quot.sound` (several
  Boolean theorems use fewer).
- `entropy_gap_checks.py`: exhaustive finite enumeration, explicit extensions,
  sampled translation checks, exact rational scale checks, and entropy/mass
  calculations.
- `entropy_gap_results.json` and `python-checks.log`: machine-readable and
  console results. The script records SHA-256 digests of the two supplied source
  artifacts.

Reproduction commands from this directory:

```
lean EntropyGap.lean > lean-build.log 2>&1
python3 entropy_gap_checks.py > python-checks.log
```

No Rule 30 finite search in this note is presented as an infinite-orbit proof,
and no existence of a Rule 30 finite-support survivor is asserted.
