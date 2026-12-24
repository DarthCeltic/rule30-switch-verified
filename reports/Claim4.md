# Claim 4 audit: Rules 90, 150, 210 and 30 on the W1/E1 seam

Scope: elementary CA local rules, white-run seam counts, east-extension
hypotheses, and finite cones. Nothing here claims Rule 30 Problem 1.

Artifacts in this directory:

- `Claim4Audit.lean` — compiled Lean 4/Mathlib file; all named theorems have a
  `#print axioms` line at the end. No `sorry`. Axioms are only
  `propext`, `Classical.choice`, `Quot.sound` (many Bool-level theorems depend
  on no axioms at all).
- `lean_axioms_output.txt` — captured successful `lean Claim4Audit.lean` output.
- `audit_claim4.py` — finite Python checks (exit 0 iff all pass).
- `audit_claim4_output.txt` — captured Python output.

## 1. Exact local rules

With neighbourhood `(l,c,r)` ordered as bits `111,110,...,000`, the rule
numbers are exactly:

- Rule 30: `F30(l,c,r) = l XOR (c OR r)` — number 30.
- Rule 90: `F90(l,c,r) = l XOR r` — number 90.
- Rule 150: `F150(l,c,r) = l XOR c XOR r` — number 150.
- Rule 210: `F210(l,c,r) = if c then l else (l XOR r)` — number 210.

`ruleNumber_f30/f90/f150/f210` in `Claim4Audit.lean` prove the four numbers by
kernel `decide`, and `audit_claim4.py` recomputes them from the truth tables.

Let `c(t)=x(t,0)`, `W1(t)=x(t,-1)`, `E1(t)=x(t,1)`, `E2(t)=x(t,2)`.  The seam
equations are:

| rule | centre `c(t+1)` | east-one `E1(t+1)` |
|---|---|---|
| 30 | `W1 XOR (c OR E1)` | `c XOR (E1 OR E2)` |
| 90 | `W1 XOR E1` | `c XOR E2` |
| 150 | `W1 XOR c XOR E1` | `c XOR E1 XOR E2` |
| 210 | `if c then W1 else W1 XOR E1` | `if E1 then c else c XOR E2` |

On a white centre cell `c(t)=0`, all four rules satisfy the same centre law

`c(t+1) = W1(t) XOR E1(t)`,

equivalently `W1(t)=c(t+1) XOR E1(t)`
(`f30_white_w1`, `f90_white_w1`, `f150_white_w1`, `f210_white_w1`).
Consequently on a white run `c(t)..c(t+w-1)=0`, `c(t+w)=1`:

- for `0 <= i <= w-2`: `W1(t+i)=E1(t+i)` because `c(t+i+1)=0`;
- for `i=w-1`: `W1(t+w-1)=NOT E1(t+w-1)` because `c(t+w)=1`.

Thus all four rules have the same `E1 <-> W1` bijection on the white run; the
difference is entirely in how `E1` evolves under `c=0`.

## 2. Rules 90 and 150: truly unconstrained W1

On a white centre cell:

- Rule 90: `E1(t+1)=E2(t)`, independent of `E1`.
- Rule 150: `E1(t+1)=E1(t) XOR E2(t)`.

At the Bool level, Rules 90 and 150 are both **left- and right-permutive**
(`f90_left/right`, `f150_left/right`):

`F(l,c,r)=F(l',c,r) <-> l=l'`, and `F(l,c,r)=F(l,c,r') <-> r=r'`.

Therefore an arbitrary binary centre ray `c(0),c(1),...` and an arbitrary `W1`
ray determine `E1` by the centre equation; then the bijectivity in the right
argument uniquely defines `E2(t)`, `E3(t)`, ... eastward, and bijectivity in
the left argument uniquely defines `W_2(t)`, `W_3(t)`, ... westward.  Setting
the initial row to these space-time sequences at `t=0` yields a genuine
two-sided orbit realizing both rays (induction on time). Hence:

- for a white run of length `w`, all `2^w` W1 words occur, not just `w+1`
  or Fibonacci many;
- for every binary centre prefix of length `N+1`, all `2^N` W1 prefixes length
  `N` occur. This is 1 bit/tick exactly.

The Python script also exhaustively checks all centre words of length 4
(`N=3`) and all W1 words for Rules 90 and 150.

Hypothesis check: the conclusion needs both directions of permutivity. Rules
30 and 210 are left-permutive but **not** right-permutive: when the middle bit
is 1, the output is independent of the right neighbour (`f30_not_right`,
`f210_not_right`). Thus their `E1` sequence cannot be chosen freely: east
extension imposes extra constraints.

## 3. Rule 30: exact white-run ratchet and `w+1` count

At a white centre cell Rule 30 gives `E1(t+1)=E1(t) OR E2(t)`, so
`E1(t) <= E1(t+1)` (`f30_white_e1_mono`, `rule30_e1_step`). On the white run
this yields `E1(t) <= ... <= E1(t+w)` (`rule30_e1_mono_interval`).

Combining with the `E1 <-> W1` bijection gives the exact ratchet
(`rule30_white_run_ratchet`):

`W1(t) <= ... <= W1(t+w-2) <= NOT W1(t+w-1)`.

Counting words satisfying this (`w >= 2`): the first `w-1` bits are
nondecreasing, hence one of `w` words `0^j 1^{w-1-j}`. The all-zero prefix
allows either final bit; every prefix ending in 1 forces final bit 0. Count
`= 2 + (w-1) = w+1`. For `w=1`, both one-bit W1 words occur, also `w+1=2`.
There is no off-by-one here.

Moreover the bound is exact in a two-sided Rule 30 orbit, not merely local.
For each `k=0,...,w` (i.e. desired `E1(t+)=0` for `t<k`, `1` for `t>=k` on
the run), put a single 1 in the initial east half-line at position `k+1`
(none if `k=w`, all east bits 0).  With left boundary `c(t)=0`, the left edge
of the light cone reaches position 1 at time `k` with value 1
(`F30(0,0,1)=1`), is 0 before that, and once position 1 is 1 it remains 1
while `c=0` (`F30(0,1,r)=1`). Hence `E1` realizes every nondecreasing word.
Choose the centre ray with `c(0..w-1)=0,c(w)=1` (arbitrary afterwards), solve
`W1(t)=c(t+1) XOR (c(t) OR E1(t))`, and extend west using left-permutivity.
Thus all `w+1` words occur for every `w`.

## 4. Rule 210: no-11 is on E1, Fibonacci is only a local upper bound

At a white centre cell Rule 210 gives

`E1(t+1) = (NOT E1(t)) AND E2(t)`.

Consequences:

1. Two consecutive `E1=1` values are impossible on white steps
   (`f210_white_e1_no11`, `rule210_e1_no11_step`).
2. If `E2(t)` is treated as a free bit at every tick, every binary E1 sequence
   with no adjacent 1s is locally realizable: when `E1(t)=1` the next is forced
   0; when `E1(t)=0` choose `E2(t)` equal to the desired next bit. The number
   of such length-`w` E1 words (equivalently W1 words under the bijection) is
   `Fib(w+2)` with `Fib(0)=0,Fib(1)=1`: `2,3,5,8,13,21,...`.  This is the
   exact local free-E2 upper bound. Note the index `w+2`; `Fib(w+1)` would be
   an off-by-one.

Two corrections are necessary:

### 4a. W1 itself is not no-11

Because the last W1 bit is the complement of `E1(w-1)`, the local condition on
the full W1 word is not "W1 has no adjacent 1s". Exact local condition: the
first `w-1` W1 bits have no adjacent 1s, and if `w>=2` then
`W1(w-2)=1` forces `W1(w-1)=1` (the last two W1 bits may be `11`, but not
`10` when the penultimate bit is 1).

Explicit witness (`f210_local_w1_011_adjacent_ones` in Lean): on centre
`0001`, `W1=011` has adjacent 1s, yet with `E1=010` and `E2(0)=1` it satisfies
all local seam equations. It also occurs in an actual Rule 210 orbit: initial
row at positions `-3..3` equal to `1100010` (zeros elsewhere) gives centres
`0001` and W1 `011` at `t=0..2` (`audit_claim4.py` checks this).

### 4b. No-11/Fibonacci is not sufficient in a full Rule 210 orbit

Rule 210 is not right-permutive when the middle bit is 1, so `E2` is not a free
bit sequence once `E1` is prescribed: `E2,E3,...` must themselves evolve.

Smallest counterexample: `w=4`, centre `00001`, `W1=1000`.  The centre law
forces `E1=1001`, which has no adjacent 1s (so the local Fibonacci condition
passes). Yet no two-sided Rule 210 orbit realizes it.  Write
`e_i=x(i,1)`, `f_i=x(i,2)`, `g_i=x(i,3)`. From `e=(1,0,0,1)`:
white-step `E1` update gives `f_1=0` and `f_2=1`. At time 0, `f_1=0` forces
`f_0=0` and `g_0=1`; at time 1, `f_2=1` gives `g_1=1`. But Rule 210 at
`(t,i)=(0,3)` has middle `g_0=1`, so `g_1` must equal the left neighbour
`f_0=0`, contradiction. This is formalized as
`rule210_unextendable_1000` in `Claim4Audit.lean` (no finite assumption beyond
the orbit equation).

Exact finite east-cone counts for Rule 210 (enumerating all `2^w` initial east
rows; west is always extendable by left-permutivity) are:

`w = 1..18:`
`2, 3, 5, 7, 11, 15, 23, 31, 47, 63, 95, 127, 191, 255, 383, 511, 767, 1023`.

These match, through `w=18`,

- `2^{m+1}-1` for even `w=2m`;
- `3*2^m-1` for odd `w=2m+1`.

This is an exact finite verification, not a proved all-`w` formula; the
apparent recursion is `A_w = 0 A_{w-1} union B_w`, where `B_w` are words
starting `10` with every odd position after index 0 equal 0 and even positions
free. At `w=4`, the exactly realized W1 words are
`0000,0001,0011,0100,0101,1001,1011` (7 words), while the local no-11 list has
8: only `1000` is eliminated.

Asymptotically the finite counts grow like `2^{w/2}` (about 0.5 bit/tick),
still exponentially larger than the claimed Rule 30 entropy
`log2(339/250) ~= 0.439357`, but strictly smaller than the local Fibonacci rate
`log2((1+sqrt5)/2) ~= 0.694242`. So the qualitative comparison "Rule 210 is
weaker than the Rule 30 ratchet" survives, while "only Fibonacci" is not a
tight description of full Rule 210 orbits.

## 5. Summary of missing hypotheses / repairs

1. "90/150 unconstrained W1 (1 bit/tick)" is correct **because** both rules are
   left- and right-permutive. It is not a consequence of locality alone.
2. Rule 210's no-11 statement applies to `E1` on white steps, not directly to
   `W1`; the final W1 bit is complemented. The last-bit constraint must be
   stated separately.
3. The Fibonacci count is exact only in the relaxed local seam model where
   `E2(t)` is free. In a genuine two-sided Rule 210 orbit, east-state
   compatibility adds constraints (smallest failure `w=4`, W1=1000). Any claim
   of exact counts must either include these constraints or explicitly assume
   only one-step seam admissibility/free east states.
4. Rule 30's white-run ratchet is exact and realizable for every `w`; its
   `w+1` count is tight in actual orbits.
5. At black centres `c=1`, Rule 30 fixes `W1=NOT c(t+1)` and Rule 210 fixes
   `W1=c(t+1)`, independent of `E1`; Rules 90/150 still depend on `E1`.
   Statements phrased only for "long white runs" need the terminal `c=1` and
   the treatment of black steps stated explicitly.

## 6. What remains open / not claimed

The Rule 210 formula above is verified only for `w<=18`; no all-`w` proof is
given here. Nothing in this audit addresses the global entropy/survivor gap,
Claim 3's rational matrix bound, or Claim 5's infinite-orbit SCC statements.
In particular, <0.44 bit/tick alone does not exclude a measure-zero or
finite-support survivor. No claim about Wolfram Rule 30 Problem 1 is made.
