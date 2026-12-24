# m7 audit: entropy < 0.4394 bits/tick does not exclude a measure-zero or singleton survivor

## 0. Bottom line

The Claim 3 count is an **upper bound on the number of finite `W1` prefixes per
center word**, or equivalently a statement that the fiber of the
`(center -> west boundary)` relation has entropy at most
`log2(339/250) = 0.439357... < 1` bits/tick.  That is not an impossibility
statement about any particular infinite orbit.

* A singleton (or finite-support) survivor has fiber entropy `0`, which is
  **below** `0.4394`, not above it.  An upper bound `N -> alpha^N` with
  `alpha > 1` cannot rule out a set of entropy `0`.
* More concretely, a prefix-closed tree can have exactly one infinite branch
  while its level-`N` size is `1` (`zeroTree`), or even while its level-`N`
  size grows faster than `(339/250)^N` (`grownTree`).  Finite dead-end
  branches can proliferate arbitrarily; only infinite extendability matters.
* The actual Rule 30 all-zero bi-infinite spacetime is already an explicit
  finite-support singleton survivor (center `0^infinity`).  The alternating
  `1010...` configuration is an explicit non-zero spatially-periodic fixed
  point.  These orbits are periodic, so they do not answer Q1, but they show
  that a bare entropy upper bound cannot exclude a periodic/singleton
  survivor.
* The only way a counting argument can rule out a survivor is to produce a
  **finite obstruction** (some level `N` with zero compatible prefixes of the
  given kind) or a stronger structural invariant.  Passing from independent
  finite cones to one full bi-infinite orbit requires a **sideways
  impedance-matching theorem** -- a compatible infinite sequence of east
  boundary states.  `GENERALIZATION.md` explicitly says its S2 edge witnesses
  are independently local and do **not** give an infinite ray.

All infinite statements below are formally checked in `Gap.lean` (Lean 4.37,
Mathlib 4.33-era environment) with no `sorry`; the `#print axioms` output in
`lean_Gap.log` contains only `propext`, `Classical.choice`, and `Quot.sound`
(and one theorem uses no axioms).  `audit_checks.py` performs the finite/exact
checks and the source-artifact cross-check.

## 1. What the entropy bound says and does not say

Let `c` be a binary center prefix/sequence and let
`T_c = { w : W1 prefixes compatible with c }` be a prefix-closed binary tree.
Write `p_N = |T_c on length N|`.

1. **König/compactness.**  For a finitely branching tree `T_c`,
   `p_N > 0` for every `N` implies that `T_c` has an infinite branch.
   Theorem `Audit.konig_binary` in `Gap.lean` proves this for arbitrary
   prefix-closed subsets of `List Bool` that meet every level.
2. Therefore a proof that a center sequence `c` has **no** infinite `W1`
   boundary must exhibit some finite `N` with `p_N = 0` (or an invariant that
   eliminates an infinite branch after gluing east data).  An upper bound
   `p_N <= C * alpha^N` with `alpha > 0` can never imply `p_N = 0`.
3. Even if `alpha <= 1` (entropy `0`), `p_N` could equal `1` at every level
   and the tree could have a unique infinite branch.  The formal countermodel
   `zeroTree` has `p_N = 1` and a unique infinite branch:
   `zeroTree_singleton_bound` proves `Nat.card {v : Fin N -> Bool |
   List.ofFn v in zeroTree} <= (339/250)^N` for every `N`, while
   `zeroTree_unique_infinite_branch` proves uniqueness of the infinite branch
   (and `zeroTree_all_false_branch` supplies it).
4. There is also no converse: exponentially many finite prefixes do not force
   two infinite branches.  In `grownTree`, any word containing `true` at
   position `j` must have length at most `2j+1`, so every branch containing a
   `true` dies and `0^infinity` is the unique infinite branch.  At level
   `N` the exact count is `2^ceil(N/2)` (checked for `N <= 12` in
   `audit_checks.py`; Lean proves the lower bound `2^(m-1)` at level `2m` in
   `grownTree_lower_bound`).  `grownTree_exceeds_alpha` proves that for
   `m >= 9`,
   `(339/250)^(2m) < |grownTree at level 2m|`,
   yet `grownTree_unique_infinite_branch` still gives a unique infinite
   branch.  Thus even a lower bound exceeding the Claim 3 rate does not
   produce multiple survivors; dead-end branches are invisible to the
   infinite-path count.

These two trees isolate the logical fallacy: `p_N` controls only finite
width, not the number of infinite extensions.  The sharp `0001` base
`(3+sqrt13)/2` (entropy `0.4309197...`) is smaller than `339/250` but still
strictly positive, so the same conclusion applies verbatim.

## 2. Explicit finite/singleton counterexamples

### 2.1 Actual Rule 30 zero orbit

`Audit.rule30_zero_orbit` in `Gap.lean` defines
`F(l,c,r) = l XOR (c OR r)` and the two-sided spacetime
`x(t,j) = false`; it proves
`x(t+1,j) = F(x(t,j-1), x(t,j), x(t,j+1))` for all `t,j : Z`, center
column `c(t)=x(t,0)=false`, and empty support
`Function.support (fun j => x(0,j)) = empty`.  This is a genuine two-sided
Rule 30 orbit, is a singleton, and has entropy `0 < 0.4394`.  It is periodic
(hence not a Q1 counterexample), but it refutes any unqualified statement
that the entropy bound excludes all finite-support/singleton survivors.
The alternating fixed configuration `x(j) = (j even)` is also a Rule 30 fixed
point (`audit_checks.py` checks it), with center `1^infinity`.

### 2.2 Seam toy model: both seam laws, unique `W1` for every center

`Gap.lean` defines `ToySeam c w := forall t, c(t+1) = w(t) XOR c(t)`.
With `E1(t)=false` and `E2(t)=c(t)`, `toy_seam_recurrences` verifies both
seam recurrences of Claims 1--2 for every center sequence `c`:

```
c(t+1) = w(t) XOR (c(t) OR E1(t)),
E1(t+1) = c(t) XOR (E1(t) OR E2(t)).
```

For every `c` and every horizon `N`, `toySeam_unique` and
`toy_compatible_prefix_unique` give exactly one compatible `W1` prefix of
length `N`; hence `toy_prefix_count_one` (`Nat.card = 1`) and
`toy_prefix_bound` (`<= (339/250)^N`).  For `c = 0^infinity`,
`toy_zero_finite_support` gives the unique `W1 = 0^infinity` with empty
support.  Thus the seam recurrences alone, even under an entropy-0 prefix
count for every center word, are consistent with a unique finite-support
survivor.  Any proof excluding it must use more than these two recurrences.

### 2.3 Projected cycles do not lift automatically

`projEdge_self` shows a projected self-loop on the west state `true` induced
by east states `Fin 3` with transition `e -> e+1` for `e=0,1`.  Every
one-step projected edge has a local witness, but `no_infinite_lift` proves
there is **no** infinite sequence of matching east states (the value
`e(t).val = e(0).val + t` would eventually exceed `2` in `Fin 3`).  This is
the exact logical shape of the S2 warning: a cycle in the projected west
graph is only a statement about independent one-block witnesses.  To turn it
into an orbit one needs a lift to a single infinite east-state path, i.e. a
sideways impedance-matching theorem.

## 3. Audit of the source artifacts

`GENERALIZATION.md` / `GENERALIZATION.json` are an S1/S2 finite-cone
diagnostic, not a proof of an entropy/impedance theorem.  The artifact itself
states:

* For period `01` and period `011`, the one-block east projection has no
  added information over the black-phase filter:
  "`01`: S={01,10} ... exactly their necessary black-phase sets";
  "The proposed east projection mechanism therefore does not generalize in
  the way hoped."
* The S2 projected graph has 8 vertices and 14 edges, with cyclic SCCs
  `{0011000,0011111,0111110,0111001}` and `{0110011,1101001}`.
  `audit_checks.py` re-parses the JSON, recomputes the SCCs, and confirms
  these numbers and the `1024 / 1048576` paired-cone count and the S1
  `8`-edge / `128`-cone figures.
* The self-loop witness `0111110 -> 0111110` with west mask `318` and east
  mask `4` replays (nearest-to-farthest bit convention) to center trace
  `00100100100` and the same seven-bit west state `0111110` at `t=3`.
* The text explicitly disclaims an infinite conclusion:
  "This is one consistent three-block cone, not an infinite ray or a
  finite-support survivor.  The graph's edge witnesses are independently
  local, so an SCC is a limitation of the projected proof, not a global
  counterexample."
  and later: "the existential S2 graph itself contains the same cycle, and
  no invariant proving when the finite outer tail must break it has been
  found."

Thus the source artifacts supply explicit finite local witnesses and an
explicit admission that the gluing/impedance-matching step is missing.

## 4. What a missing "sideways impedance-matching theorem" would have to say

Let a candidate survivor be a center sequence `c` together with a sequence of
west-block states `s_0, s_1, ...`.  For each projected edge
`s_i -> s_{i+1}` suppose there exist east states `e_i, e_i'` making a finite
Rule 30 cone.  The projected graph checks only

```
forall i, exists e_i e_i', Cone(s_i, e_i; s_{i+1}, e_i').
```

A full two-sided orbit needs a single sequence `e_0, e_1, ...` with

```
exists e_0 e_1 ..., forall i, Cone(s_i, e_i; s_{i+1}, e_{i+1}),
```

and, at the level of the full cellular automaton, a bi-infinite space-time
configuration agreeing on all overlaps.  The missing theorem is exactly the
implication from the first statement (plus a coherence condition on the
finite cones) to the second.  Equivalently one may prove a direct finite
obstruction (`p_N = 0` for some `N`) or an invariant/ranking function on the
joint east-state graph.  An entropy bound alone is neither.

The standard compactness/König argument applies only after one has a
**coherent finitely branching tree of joint finite windows**: if every finite
space-time cylinder matching `c` is realized, Tychonoff compactness (or
König for the binary tree of finite cylinder codes) produces a global
two-sided orbit.  Independent S2 edge witnesses do not form such a coherent
tree; the toy `no_infinite_lift` example shows precisely how one-step
witnesses can fail to compose.

## 5. Arithmetic and finite checks

`audit_checks.py` output:

```
log2(339/250) = 0.4393571784742569
sharp 0001 log2((3+sqrt(13))/2)/4 = 0.4309197421541639
(339/250)^2 = 1.838736 < 2
(2/(339/250)^2)^9 > 2
zeroTree counts = 1, grownTree counts = 2^ceil(N/2), for N=0..12
toy seam unique compatible prefix for every tested c,N
Rule 30 zero and alternating fixed points verified
S2: 8 vertices, 14 edges, 1024/1048576 cones, two cyclic SCCs, self-loop replay OK
```

## 6. Remaining open gap (do not overclaim Q1)

The Claim 3-type entropy bound at `0.4394 bits/tick` proves at most a
sub-maximal growth rate for the fiber of `W1` boundary data over center
columns, assuming all block and boundary cases are handled.  It does **not**
prove that no finite-support, singleton, periodic, or measure-zero survivor
exists; a singleton has entropy `0` and the finite-prefix trees above show
that prefix counts of either `1` or `> alpha^N` are compatible with a unique
infinite path.  To exclude a surviving candidate one still needs either:

1. a finite obstruction (an empty compatibility level for its center word),
2. a full east/west impedance-matching theorem (coherent infinite lift), or
3. an invariant/ranking argument on the joint lifted state space.

Neither the source artifacts nor a bare entropy upper bound supplies these.
In particular, no claim is made here that Rule 30 Problem 1 (Q1) is solved.
