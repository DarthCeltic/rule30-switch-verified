# Concrete Rule 30 orbit audit (member m4, direction d7)

## Outcome

I found and formally verified two exact, nonzero, two-sided Rule 30 orbits with
periodic center columns.  In particular, two cyclic states in the supplied S2
projection really do lift to infinite orbits.  This is a counterexample to any
meta-assertion that projected cycles are necessarily finite-patch artifacts.
It is **not** a counterexample to the stated SCC1/SCC2 disjunction: both examples
lie in SCC1.  It is also not a solution or refutation of Wolfram Q1, because the
initial rows are periodic backgrounds, not the single-black-cell row.

A separate exhaustive finite-support search found no nonzero periodic-center
candidate in its bounded search range.  This is only a finite negative result.

## Exact local rule and coordinates

The rule used everywhere is

```
F(l,c,r) = l XOR (c OR r)
```

equivalently the eight outputs for `000,001,010,011,100,101,110,111` are
`0,1,1,1,1,0,0,0`.  In the integer implementation, bit `i` is coordinate `i`;
thus W1 is bit `-1` (or residue 11 on a 12-ring), and the center is bit 0.

## A nonzero fixed row with constant center

Define `altOrbit(t,i)=true` exactly when `i` is even, independently of `t`.
The Lean theorem `altOrbit_step` proves, for every pair of integers `t,i`,

```
altOrbit(t+1,i) = F(altOrbit(t,i-1),altOrbit(t,i),altOrbit(t,i+1)).
```

Additional proved values are

- center `altOrbit(t,0)=1`;
- `W1=altOrbit(t,-1)=0`;
- `E1=altOrbit(t,1)=0` and `E2=altOrbit(t,2)=1`.

The all-zero finite-support orbit is also included as a trivial control.
These examples show that actual Rule 30 survivors can have zero temporal
entropy.  They do **not** prove that all W1 streams compatible with the same
center form a singleton.

## An exact two-sided orbit with center `(001)^infinity`

Use spatial period 12 and temporal period 3.  The three rows, written from
coordinate 11 down to coordinate 0, are

```
 996 = 001111100100
1086 = 010000111110
3651 = 111001000011
```

Rule 30 sends `996 -> 1086 -> 3651 -> 996` on the ring.  Periodically extending
each row to all integer coordinates therefore gives a genuine orbit for all
integer times, including negative times.  Its center values at phases `0,1,2`
are `0,0,1`, and its W1 values in this spatial phase are also `0,0,1`.

At time zero, the nearest-to-farthest west state `(W1,...,W7)` is `0011111`.
After three ticks the entire row, hence this state, returns.  Consequently
`0011111 -> 0011111` is not merely a projected graph edge: it has an explicit
infinite-orbit realization.

The one-cell spatial translate has rows

```
1992 = 011111001000
2172 = 100001111100
3207 = 110010000111
```

with the same temporal cycle and center `(001)^infinity`.  Its W1 block is
`011`, and its seven-bit west state is `0111110`, giving a second realized
self-loop `0111110 -> 0111110`.

Both edges occur in `GENERALIZATION.json`, and both states belong to its SCC1.
At aligned phase zero, both examples satisfy `W1(0)=0` and `W1(2)=1`.
Accordingly, these examples provide positive evidence about realizability but
do not test the SCC2 branch or refute Claim 5.

### Logical repair prompted by the examples

For an exact finite projected transition graph:

- acyclicity can rule out an infinite projected path (subject to proving that
  every orbit projects to graph edges);
- cyclicity alone cannot produce an infinite orbit, because independently
  witnessed edges need not glue;
- conversely, cycles cannot automatically be discarded as artifacts.  The two
  cycles above do glue, by explicit periodic rows.

Thus an impossibility proof for a particular Q001 initial condition must use
that condition (for example finite support or a single black cell) and its
propagation, not just a general assertion about cyclic SCCs.  The examples here
do not satisfy that initial condition and have no direct Q1 consequence.

## Finite-support search and its limits

`search_orbits.py` enumerates every bit row on `[-r,r]` for `r=0,...,5`, with
redundant representations allowed: 2,730 encoded initial rows in total.  It
computes 240 ticks exactly and looks for an observed suffix of length at least
80 with a period at most 24.  Only the six representations of the zero row were
returned (`search_orbits.out`).  In particular, no nonzero finite-support
candidate was found in this range.

This does not prove absence at larger radii, later transients, or larger
periods.  Even a returned nonzero candidate would require an additional global
argument before eventual periodicity could be asserted.

## Verification artifacts

- `Rule30Periodic.lean`: 31 proved theorems, each followed by `#print axioms`.
  It defines the integer orbits, proves the local rule for all integer
  space-time coordinates, proves the time/space periods, the center and W1
  residue formulas for every integer time, and both seven-bit west prefixes.
- `Rule30Periodic.out`: successful Lean output.  Every theorem uses no axioms or
  only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.
- `verify_periodic.py`: independent scalar truth-table replay.  It checks the
  local equation for both 12-residue orbits and the alternating orbit at every
  integer `t,i` in `[-30,30]`, checks both self-loops against the supplied JSON,
  and cross-checks the integer bit-plane identity on 256 padded rows.
- `verify_periodic.out`: all checks passed.
- `search_orbits.py`, `search_orbits.out`: finite-support search and output.
- `search_periodic_rows.py`, `search_periodic_rows.out`: exhaustive small-ring
  search used to discover the examples; every ring rule was checked against a
  scalar implementation.

Reproduce from this directory with:

```bash
lean Rule30Periodic.lean
python3 verify_periodic.py
python3 search_orbits.py
python3 search_periodic_rows.py
```

No claim is made that Q1, Q001, or the full Claim 5 dichotomy is solved.
