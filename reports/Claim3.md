# Claim 3 audit: matrices, rigorous bound, orientation, and 0001 asymptotics

Member `m1`, direction `d2`.  Companion files:
[Claim3.lean](Claim3.lean) and [claim3_checks.py](claim3_checks.py).

## Verdict in brief

1. **The two matrices are exact row transitions**, in the right orientation and
   under a precise two-state interpretation, for all white/black run pairs
   `0^w 1^b` with `w,b >= 1`.  They count the Laws 1-2 projected W1 choices,
   not arbitrary uncontrolled W1 strings.  The `w = 1` case is easy to get
   wrong but does fit the same formula if Claim 2's forced first bit is kept
   as `c(t+1)` (which is `1`, not `0`, when the following white run has length 1).
2. **The literal rational inequality**
   `M_{w,b} (50,37)^T <= (339/250)^(w+b) (50,37)^T`
   is **true componentwise for all `w,b >= 1`**.  Lean proves it for all
   natural `w,b`, not just by finite search.
3. **Orientation caveat.**  `M_{w,b}` is a row-transition matrix; the displayed
   column inequality is valid for a **backward suffix-weight** induction (or,
   equivalently, in the transposed forward convention).  It is **false** as a
   forward row-count componentwise invariant with vector `(50,37)`: for
   `(w,b)=(3,1)`, `(50,37) M_{3,1} = (87,224)`, while
   `r^4(50,37) ~= (169.05,125.10)`.  This is not a fatal flaw if used in the
   backward direction, but it must be stated; a naive forward induction is
   invalid.
4. **Uniform `O(r^N)` prefix bound holds** for every infinite binary center
   sequence, with explicit constant `100/37` (not optimized), provided one
   uses the free initial state and handles partial final runs separately.
   If the center prefix only specifies `c(0..N-1)` and not `c(N)`, multiply by
   `2` for the possible unforced last W1 bit when `c(N-1)=1`.
5. **Entropy constants:** `log2(339/250) = 0.439357178474...` (rounds to
   `0.4394`).  For the periodic center `(0001)^infinity`, the exact projected
   count is `a_k = 1,4,13,43,142,469,1549,5116,...` with
   `a_{k+2}=3a_{k+1}+a_k`; its exact rate is
   `((3+sqrt13)/2)^(1/4)`, giving
   `log2((3+sqrt13)/2)/4 = 0.430919742154...` (matches `0.43092`).
   The `339/250` bound is **not** sharp for `0001`: the gap is about
   `0.008437` bits/tick.  The 0001 rate is exact for that periodic word (and
   for the Laws 1-2 projection); a global joint-spectral-radius proof that no
   other center word exceeds it was not established here.
6. **The claimed entropy argument cannot by itself exclude a singleton or
   finite-support survivor.**  An exponential bound `C r^N` with `r>1` allows
   at least one infinite branch.  A separate sideways/east-impedance-matching
   argument is missing.

---

## 1. Seam identities and the two local laws

Write `r=339/250`, and let `c(t)=x(t,0)`, `W1(t)=x(t,-1)`,
`E1(t)=x(t,1)`, `E2(t)=x(t,2)`.  Rule 30 `F(l,c,r)=l xor (c or r)` gives

```
c(t+1)  = W1(t) XOR (c(t) OR E1(t)),
E1(t+1) = c(t)  XOR (E1(t) OR E2(t)).
```

Consequences used below:

* If `c(t)=1`, then `c(t+1)=not W1(t)`, so
  `W1(t) = not c(t+1)`, independently of the east bits.
  Also `E1(t)=1 => E1(t+1)=0`; if `E1(t)=0`, either next E1 bit is possible
  (by choosing E2).
* If `c(t)=0`, then `W1(t) = c(t+1) XOR E1(t)`, and
  `E1(t+1) = E1(t) OR E2(t) >= E1(t)` as booleans (`0<1`).
  If `E1(t)=0`, either next E1 bit is possible.

### Claim 1 (white run)

On `c(t)..c(t+w-1)=0`, `c(t+w)=1`, the zero-center steps give
`E1(t) <= E1(t+1) <= ... <= E1(t+w)`.  For `s=t..t+w-2`, `c(s+1)=0`
implies `W1(s)=E1(s)`; for the last zero `s=t+w-1`,
`W1(s)=not E1(s)`.  Hence

```
W1(t) <= ... <= W1(t+w-2) <= not W1(t+w-1).
```

The possible length-`w` W1 patterns are exactly

```
S_w = { 0^{w-1} 1 } union { 0^k 1^{w-1-k} 0 : k = 0,...,w-1 },
```

of cardinality `w+1`.  (For `w=1`, `S_1={0,1}` and the chain of `<=` is
empty.)  This is correct, but it is only a necessary projection condition.

### Claim 2 (isolated black)

For `c(tB-1)=0, c(tB)=1, c(tB+1)=0`:

```
E1(tB-1) = 1 XOR W1(tB-1) = not W1(tB-1).
```

If `W1(tB-1)=0`, then `E1(tB-1)=1`, hence
`E1(tB)>=E1(tB-1)=1` gives `E1(tB)=1`; with `c(tB)=1`,
`E1(tB+1)=not(E1(tB) OR E2(tB))=0`.  Finally, at the zero `c(tB+1)=0`,
`W1(tB+1)=c(tB+2) XOR E1(tB+1)=c(tB+2)`.  So Claim 2 is correct when
`tB-1` exists and `c(tB+2)` is known.  For a finite center prefix ending at
`tB+1`, the conclusion is unavailable without the lookahead bit `c(tB+2)`.

## 2. Exact two-state transition matrices

At the start of a maximal white run of length `w` followed by `b>=1` black
bits, use two states:

* state `0`: unrestricted, i.e. `E1` at the white-run start may be `0` or `1`;
* state `1`: `E1` at the white-run start is forced to `0`.  This is equivalent
  to the restriction imposed by Claim 2 after a preceding isolated `1`
  (`b_prev=1`) whose preceding white run ended in W1 bit `0`.

A maximal white run `0^w` followed by `1^b` contributes `w+1` patterns from
state `0` and `w` patterns from state `1`:

* from state `0`, `S_w` splits by its last bit: one pattern ending in `1`
  (`0^{w-1}1`) and `w` patterns ending in `0`;
* from state `1`, the first W1 bit is forced to `c(t+1)` (`0` if `w>=2`, `1`
  if `w=1`), leaving one pattern ending in `1` and `w-1` ending in `0`
  (also valid at `w=1`: `1` ending pattern only, `0` ending patterns `w-1=0`).

After the black run:

* if `b=1`, the next center bit is `0`, so Claim 2 says a last white-run W1
  bit `0` forces state `1` for the next white run; last bit `1` leaves state
  `0`;
* if `b>=2`, Claim 2's hypothesis `c(tB+1)=0` fails, so the next white run is
  always unrestricted (state `0`).

Therefore the row transition matrix on `(state0,state1)` counts is exactly

```
M_{w,1} = [[1, w],
           [1, w-1]]

M_{w,b} = [[w+1, 0],
           [w,   0]]      (b >= 2).
```

The rows sum to `(w+1, w)` in both cases, as expected.  `claim3_checks.py`
enumerates all E1/W1 trajectories and verifies every matrix row for
`1<=w<=7`, `1<=b<=6`, and verifies that the resulting matrix product count
equals the exact E1-projection count for all center prefixes of length `<=10`
and random prefixes up to length `40`.

`w=1` is a useful trap: state `1` forces the first W1 bit to `c(t+1)=1`, not
to `0`, because the next center bit after a one-zero white run is `1`.  With
that convention `M_{1,1}=[[1,1],[1,0]]` and `M_{1,b>=2}=[[2,0],[1,0]]` are
correct.

## 3. Exact rational matrix inequality

Set `v=(50,37)^T`.  For `b=1`,

```
M_{w,1} v = (37w+50, 37w+13)^T,
```

and for `b>=2`,

```
M_{w,b} v = (50(w+1), 50w)^T.
```

We need, for all `w,b>=1`,

```
M_{w,b} v <= r^{w+b} v    componentwise,   r=339/250.
```

It suffices to prove four one-variable inequalities:

```
(A) 37w+50 <= 50 r^{w+1}
(B) 37w+13 <= 37 r^{w+1}
(C) w+1      <= r^{w+2}
(D) 50w      <= 37 r^{w+2}.
```

For `b>=2`, `r^{w+b} >= r^{w+2}` since `r>1`, so `(C)` and `(D)` imply the
second component inequalities.  The induction certificate proved in
[Claim3.lean](Claim3.lean) is:

* `(A)` base `w=1,2`, step `n>=2`, using
  `(r-1)(37n+50) >= (89/250)*124 > 37`;
* `(B)` base `w=1,2,3`, step `n>=3`, same linear margin;
* `(C)` base `w=1,2`, step `n>=2`, using `(89/250)(n+1) >= (89/250)*3 > 1`;
* `(D)` base `w=1,2,3`, step `n>=3`, using `(89/250)*50*3 > 50`.

Each step says that if the linear left side is at most `X`, then the next
linear left side is at most `X+a <= rX`, because `a <= (r-1)X`.  The Lean
theorem `matrix_bound` packages all cases; the worst tested rational ratio is
at `(w,b,component)=(2,1,0)`, equal to

```
124 / (50 r^3) = 38750000/38958219 = 0.994655325491... < 1.
```

Thus the literal claimed inequality is confirmed for all `w,b>=1`.

### Orientation warning (important repair/clarification)

`M_{w,b}` acts on a **row** vector of state counts: `(u0,u1) -> (u0,u1) M`.
The inequality `M v <= r^{w+b} v` is a column inequality.  It is the correct
ingredient for backward suffix DP: if `q` is a vector of numbers of allowed
suffix completions from the two states, then `q <= C r^T v` propagates through
`M_1...M_k` because the matrices are nonnegative.

It does **not** hold for forward row counts with the same vector `v`.
Explicit counterexample:

```
(50,37) M_{3,1} = (50+37, 150+74) = (87,224),
r^4 (50,37) ~= (169.0475, 125.0952),
224 > 125.0952.
```

So a proof that says "start with `(50,37)` and induct forward using
`M v <= r^{w+b} v`" is wrong as written; the correct statement uses terminal
suffix weights or transposed matrices and then sums the states at the end.
The Lean theorem `forward_row_bound_fails` records the exact failure at
`(w,b)=(3,1)`.

## 4. Uniform prefix bound for every center sequence

Fix an infinite binary center sequence `c: N -> {0,1}`.  A projected W1
prefix of length `N` is a choice of `W1(0..N-1)` satisfying the direct seam
rule for `c(t)=1`, Claim 1 on every complete white run inside the prefix, and
Claim 2 wherever applicable.  Actual Rule 30 orbits are a subset of these
projected choices, so an upper bound on projected choices is an upper bound
on actual compatible W1 prefixes.

Decompose the center prefix as follows:

1. Leading black run (possibly empty): its W1 bits are forced by the next
   center bit, so it contributes factor `1`.  The first white run starts in
   state `0` because there is no preceding `0,1,0` pattern.
2. A maximal list of complete blocks `0^{w_i} 1^{b_i}` followed by a zero
   (or ending at the horizon): apply the row matrices `M_{w_i,b_i}`.
3. A final partial segment of length `T`: either a cut white run, or a white
   run followed by a partial black run, or no segment (`T=0`).  Its number of
   completions from either state is at most `T+1` (and from state 1, at most
   `T`), because a cut zero run gives a nondecreasing W1 sequence and a cut
   black run adds only forced bits.  The Lean lemma `tail_bound` proves
   `T+1 <= 2 r^T` for all `T`, so the terminal completion vector `q` obeys
   `q <= 2 r^T (1,1)^T <= (2 r^T / 37) v`.

Let `S` be the total length of complete blocks, so `N=S+T`.  Since the
matrices `M_{w,b}` are entrywise nonnegative (`MbQ_nonneg`), `product_bound`
and `matrix_bound` give

```
M_1 ... M_k v <= r^S v.
```

Starting from the free state row `e_0=(1,0)` and multiplying the terminal
bound gives

```
#compatible projected W1 prefixes of length N
  <= (1,0) M_1 ... M_k q
  <= (2 r^T / 37) (1,0) M_1 ... M_k v
  <= (2 / 37) r^(N) * 50
  = (100/37) r^N.
```

If the center is only specified on `0..N-1` (without `c(N)`), then when
`c(N-1)=1` the last forced W1 bit has at most two possible values, so the
constant merely doubles to `200/37`.  This is a uniform constant independent
of the center word.

Special boundary cases are therefore repaired rather than ignored:

* **Leading blacks:** factor 1, initial state 0; handled.
* **Partial final white/black block:** polynomial tail `T+1`, absorbed by
  `2 r^T`; handled.
* **Constant zero tail:** exact projected W1 tail count is `T+1` (a switch
  point in a nondecreasing sequence), not exponentially small.  It is still
  `<= 2 r^T`, so it obeys the bound, but for an infinite all-zero center
  there are countably many infinite projected W1 sequences (switch at any
  finite time or never).  Thus the bound controls finite prefixes only and
  does not imply a finite or unique infinite survivor.
* **Constant one tail:** W1 is forced to `0` there; harmless.
* **Two-sided past:** if the first white run is already restricted by a past
  Claim-2 event, using state 0 only enlarges the count, so the bound remains
  valid.
* **`w=1`:** included in the matrices once Claim 2's forced first bit is
  treated as `c(t+1)`.

## 5. The `(0001)^infinity` rate

For center `(0001)^infinity`, every complete block has `(w,b)=(3,1)` and
the first white run starts free.  The transition matrix is

```
A = M_{3,1} = [[1,3],
               [1,2]],
```

with characteristic polynomial `x^2 - 3x - 1`.  If `a_k` is the number of
projected W1 prefixes through `k` blocks (horizon `4k`), then

```
a_k = (1,0) A^k (1,1)^T,
a_0,a_1,... = 1,4,13,43,142,469,1549,5116,...,
a_{k+2} = 3 a_{k+1} + a_k.
```

This recurrence and the values are verified in Lean (`M31_sq`,
`M31_pow_rec`, `a0001_rec`, `a0001_0` ... `a0001_7`), as are the closed
form (`a0001_eq_closed`) and the entropy limit (`a0001_entropy_tendsto`),
and independently by exact NFA counting in Python for `k<=7`.

The eigenvalues are

```
lambda = (3 + sqrt13)/2 ~= 3.3027756377319946,
mu     = (3 - sqrt13)/2 ~= -0.3027756377319946,
```

with `|mu|<1` and `lambda>1`.  Hence

```
a_k ~= alpha lambda^k,   alpha = (5+sqrt13)/(2 sqrt13) > 0,
lim (1/(4k)) log2 a_k = (1/4) log2 lambda
                      = 0.4309197421541639... .
```

This matches the claimed `0.43092`.  Lean proves the exact limit directly:
`a0001_entropy_tendsto` states

```
Tendsto (fun k => Real.logb 2 (a0001 k) / (4*k)) atTop
  (nhds (Real.logb 2 ((3+sqrt13)/2) / 4)),
```

using the closed form `a_k = alpha lambda^k + beta mu^k` and
`|mu/lambda|<1`.  Meanwhile
`log2(339/250) = 0.4393571784742568...`; the difference is
`0.008437436320...` bits/tick.  Lean proves the exact algebraic inequality
`r^4 > lambda` (`r_fourth_gt_lam31`), which is equivalent to
`log2 r > (1/4) log2 lambda`.

Thus:

* `0.4394` is a valid rounded upper-bound exponent, but it is not sharp.
* `0.4309197...` is the exact asymptotic exponent of the `0001` periodic
  family in the Laws 1-2 projection.
* A Pareto dynamic-programming search over complete block decompositions up to
  `N=80` (in `claim3_checks.py`) gives maximum `a_k` at `(3,1)^k` for every
  multiple of 4, and no tested mixed
  product of small blocks exceeded it; this is numerical evidence that
  `0001` may be globally extremal for the projection, but no joint-spectral
  radius proof of that stronger statement is included here.  Do not present
  "globally sharp among all center sequences" as proved by the `339/250`
  matrix inequality alone.

## 6. What this does and does not imply for Rule 30 Q1

Even for the sharper `0001` exponent `0.43092 < 1`, the prefix bound is an
exponential `O(r^N)` bound with `r>1`, not a subexponential or empty-tree
bound.  Countably many infinite projected sequences can remain in such a
tree (the constant-zero center already has countably many projected W1
tails).  In particular an entropy bound below `0.44` bits/tick does not
exclude:

* a measure-zero set of center sequences;
* a singleton infinite orbit;
* a finite-support orbit or other exceptional branch;
* Wolfram Rule 30 Problem 1.

Excluding those requires an additional theorem that couples the projected
seam choices sideways/eastward to the rest of the Rule 30 space-time (an
impedance-matching or boundary-consistency theorem), or a genuinely
subexponential/empty finite-compatibility-tree bound.  No such theorem is
present in the source artifacts or in the Claim 3 matrix accounting.

## 7. Reproducibility

* Lean: `lean Claim3.lean` (Lean 4.37.0, Mathlib snapshot in VM).
  All printed axioms are exactly `[propext, Classical.choice, Quot.sound]`;
  there is no `sorry`/`admit`.
* Python: `python3 claim3_checks.py`.  It performs exact integer/rational
  checks and prints the two transcendental constants to 50 digits.
