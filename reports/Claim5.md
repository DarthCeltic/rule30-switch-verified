# Independent audit of Claim 5 / S1 / S2

## Verdict

The finite S1/S2 data in `GENERALIZATION.json` are reproducible.  The graph also
implies the stated forward dichotomy for every genuine infinite Rule 30 orbit
with center `(001)^∞`.  Two qualifications in the displayed Claim 5 are wrong
or missing:

1. **The fixed-block SCC1 `iff` is false.**  The SCC2 vertex `0110011` also has
   `W1(3m)=0` and `W1(3m+2)=1`.
2. **The exact SCC2 word `(011101)^∞` needs a phase hypothesis.**  It is forced
   when the block-zero vertex is `0110011`.  Starting at the other SCC2 vertex
   `1101001` forces `(101011)^∞`, a rotation by three ticks.

The correct global repair of the first statement is: eventual SCC1 is
equivalent to `W1(3m)=0` for **all sufficiently large** `m`.  These repairs are
proved for exact projected paths in `Claim5.lean`.

Nothing here solves, or claims to solve, Wolfram's Q1.

## Independent finite replay

The protocol used here is the one documented in `GENERALIZATION.md`: mask bit
zero is the nearest west/east cell, the initial center is zero, and states are
printed nearest-to-farthest west.  All updates use scalar
`F(l,c,r)=l XOR (c OR r)`.

- `small_scalar_audit.py` independently obtains 16 valid radius-4 S1 cones and
  exactly `S1={0011,0110,0111,1101}`.
- It obtains 128 valid radius-7 two-window cones and the same eight S1 graph
  edges as the JSON.
- The same radius-7 enumeration gives exactly the eight stated S2 states.
- `s2_scalar_audit.cpp` enumerates all 1,048,576 radius-10 paired cones.  It
  obtains exactly 1,024 cones satisfying `00100100100` and exactly the JSON's
  14 directed edges.  The graph's cyclic SCCs are the stated four-vertex SCC1
  and two-vertex SCC2.

These checks do not use the source Python implementation or its bitplanes.

## Exact W1 traces and the counterexample

For each source state, every valid radius-10 cone has the same W1 trace at
`t=0,1,2,3`:

| Source state | Status | W1 trace |
|---|---|---|
| `0011000` | SCC1 | `0010` |
| `0011111` | SCC1 | `0010` |
| `0110011` | SCC2, called A below | `0111` |
| `0111001` | SCC1 | `0110` |
| `0111110` | SCC1 | `0110` |
| `1101000` | transient | `1010` |
| `1101001` | SCC2, called B below | `1010` |
| `1101111` | transient | `1010` |

This uniqueness has a direct local explanation.  Given center bits `0,0,1`,
W1 at times 0 through 3 depends only on W1,W2,W3,W4 at block start.  Lean's
`westTrace_correct` derives this from the scalar recurrences, with no east-state
hypothesis.  Separately, `black_zero_next_forces_w1` proves that center 1
followed by center 0 forces W1=1 directly from the center seam equation.

An explicit valid cone is `west_mask=230`, `east_mask=112`.  Scalar replay gives

```
center(t=0..10) = 00100100100
state(t=0)      = 0110011   (SCC2/A)
state(t=3)      = 1101001   (SCC2/B)
W1(t=0..9)      = 0111010111
```

Thus `W1(0)=0` and `W1(2)=1`, but the block state is not in SCC1.  This is a
finite-cone counterexample to the fixed-block `iff`; it is not presented as an
infinite-orbit counterexample.

## What the finite graph proves about infinite orbits

Let `p(m)` be the seven-bit west state at time `3m`.  A genuine one-sided
infinite orbit with center `(001)^∞` supplies a cone for every three-block
window, so it yields an infinite path in this exact finite graph.  The graph
argument is elementary:

- SCC1 is closed.
- Every edge starting outside SCC2 lands in SCC1 (including edges from the two
  transient vertices).
- Consequently an infinite projected path either eventually enters and stays
  in SCC1, or belongs to SCC2 at every block.

This proves the necessary dichotomy for actual orbits; two-sidedness is not
needed for the forward argument.  The converse is false as a general inference:
an SCC or an infinite graph path does not by itself construct a global Rule 30
orbit, because independently chosen edge witnesses need not glue.

In SCC2, the only internal edges are `A -> B` and `B -> A`.  The trace table
therefore gives

```
A,B,A,B,...  => W1 = (011101)^∞
B,A,B,A,...  => W1 = (101011)^∞.
```

Both have minimal period six.  If an SCC2 two-sided orbit exists in either
phase, shifting it by three ticks gives the other phase, with the same center
period.  No global SCC2 orbit is asserted to have been constructed here.

The Lean file proves the graph dichotomy, both complete six-tick patterns, the
fixed-block refutation, and the repaired equivalence

```
EventuallySCC1 p  <->  exists N, forall m >= N, W(3*m)=false.
```

## Realizable SCC1 cycle and the limit of the search

`Claim5Ring.lean` verifies a concrete 12-bit spatial ring cycle

```
996 -> 1086 -> 3651 -> 996
```

under the exact numeric bit-rotation form of Rule 30.  Its center trace is
`001001...`; W1 over one three-tick block is `001`; and its seven-bit state at
each block boundary is `0011111`.  Repeating the three rows for all integer
times gives a genuine two-sided periodic orbit realizing an SCC1 self-loop.
It is a spatially periodic infinite-support background, not a finite-support
or single-black-cell witness.

`ring_scc2_search.cpp` exhaustively checked spatial ring widths 1 through 32
for rows whose center starts `001001` and whose whole row returns after three
or six ticks.  It found only two rows at width 12 and two at width 24, all in
SCC1 (the width-24 rows repeat the width-12 pattern).  It found no SCC2 ring in
that restricted class.  This does **not** rule out SCC2 orbits with longer
spatial/temporal periods or nonperiodic rows.

## Lean verification

Run:

```
lean Claim5.lean
lean Claim5Ring.lean
```

Both complete with zero errors and zero `sorry`.  Every theorem has a
`#print axioms` command; outputs are in `Claim5.out` and `Claim5Ring.out`.
There is no `sorryAx` and no nonstandard axiom.  Reported dependencies are only
`propext`, `Classical.choice`, and `Quot.sound` (some computations use none).
The remaining messages in `Claim5.out` are linter/deprecation warnings only.

Reproduction scripts and raw outputs:

- `small_scalar_audit.py`, `small_scalar_audit.out`
- `s2_scalar_audit.cpp`, `s2_scalar_audit.out`
- `ring_scc2_search.cpp`, `ring_scc2_search_p32.out`
- `Claim5.lean`, `Claim5.out`
- `Claim5Ring.lean`, `Claim5Ring.out`
