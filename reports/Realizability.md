# Rule 30 seam realizability audit (direction d8)

## Verdict

The displayed center and `E1` equations are valid consequences of a real Rule
30 orbit, but they are **not a complete specification of orbit-compatible
trajectories**. Adding an `E2` equation, Laws 1/2, and projecting away every
auxiliary east state still does not repair this.

There is an explicit infinite forward-time pair `(c,W1)` that is admitted by
these local constraints but is not the pair of columns of any Rule 30 orbit.
This refutes exactness/completeness of the local switch model. It does **not**
by itself refute an exponential **upper bound** proved over the larger set of
locally compatible strings: actual orbit-compatible strings form a subset, so
an upper bound for the superset can remain sound. It does refute identifying
the two sets, claiming sharpness from that identification, or using a local
path/SCC as an infinite-orbit witness without further extension arguments.

No claim about solving Wolfram Rule 30 Problem 1 is made.

## Exact local semantics

The Lean file defines

```text
F(l,c,r) = l XOR (c OR r)
Orbit x := forall t i, x(t+1,i) = F(x(t,i-1),x(t,i),x(t,i+1)).
```

For every actual orbit it proves the center, `E1`, `E2`, and `W1` equations.
The latter two necessarily involve `E3` and `W2`, respectively.

The pointwise extension theorem is exact:

```text
(exists r, n = F(a,b,r)) <-> (b = 1 -> n = NOT a).
```

If `b=0`, choose `r=a XOR n`; if `b=1`, the right bit cannot affect the
output. The sequence version shows that these conditions at all times yield
one abstract right-neighbor trajectory. They do not guarantee that the new
trajectory itself has a right extension.

By contrast, the left neighbor is always uniquely solvable:

```text
l = n XOR (c OR r).
```

`westColumn_seam` recursively extends arbitrary center and `W1` trajectories
through the whole west half-plane. Thus the counterexamples below are genuinely
east-side failures, not missing west witnesses.

## Main counterexample after projection

Define forward-time Boolean columns by their nonzero times:

| column | times at which it equals 1 |
|---|---|
| `c=gapC` | `{2}` |
| `W1=gapW` | `{2}` |
| `E1=gapE1` | `{1,2}` |
| `E2=gapE2` | `{0,1}` |
| `E3=gapE3` | `{2}` |

They are zero at every other time. In particular the first seven bits are

```text
t     0 1 2 3 4 5 6
c     0 0 1 0 0 0 0
W1    0 0 1 0 0 0 0
E1    0 1 1 0 0 0 0
E2    1 1 0 0 0 0 0
E3    0 0 1 0 0 0 0
```

`gap_center_seam`, `gap_east1_seam`, and `gap_east2_seam` prove all three local
recurrences for every natural `t`.

### Laws 1 and 2 hold for this abstract data

`gap_white_run_shape` proves that a positive-length white run ending in black
is exactly one of `(t,w)=(0,2)` or `(1,1)`.

* At `(0,2)`, the `E1` word is `011` and the `W1` word is `01`; hence `E1` is
  nondecreasing and the ratchet endpoint satisfies `W1(0) <= NOT W1(1)` since
  both sides of that comparison are zero. The one-bit prefix before the last
  `W1` bit is trivially nondecreasing.
* At `(1,1)`, the `E1` word is `11`; there is no length-`w-1` `W1` prefix
  constraint.
* The infinite white tail has no terminating black cell, so Claim 1 imposes no
  additional finite-run condition.

The only isolated black center cell is at `tB=2`. There `W1(tB-1)=W1(1)=0`,
the required `E1` values at times `1,2,3` are `1,1,0`, and
`W1(3)=0=c(4)`. `gap_claim2` proves the required conclusion whenever the
center is black (all other times are impossible).

### No orbit has even the projected `(c,W1)` pair

The theorem `gap_not_realizable_projected` assumes an arbitrary actual orbit
with `c=W1=1` exactly at time 2. It does not assume any of the auxiliary `E1`,
`E2`, or `E3` values above. Write `a(t)=x(t,1)`, `b(t)=x(t,2)`, and
`d(t)=x(t,3)`.

1. Center equations at `t=0,1,3,4,5` force respectively
   `a(0)=0`, `a(1)=1`, `a(3)=a(4)=a(5)=0`.
2. East-1 equations at `t=0,1,3,4` then force
   `b(0)=1`, `a(2)=1`, `b(3)=0`, `b(4)=0`.
3. East-2 equations at `t=0,1` force `b(1)=1`, `b(2)=0`.
4. East-2 at `t=2` gives
   `0=b(3)=F(a(2),b(2),d(2))=1 XOR d(2)`, hence `d(2)=1`.
5. East-2 at `t=3` gives
   `0=b(4)=F(a(3),b(3),d(3))=d(3)`, hence `d(3)=0`.
6. But the actual Rule 30 equation at `(t,i)=(2,3)` gives
   `d(3)=F(b(2),d(2),x(2,4))=F(0,1,x(2,4))=1`, contradiction.

Therefore no choice of farther-east states can realize this projected pair.
`exists_projected_seam_data_without_orbit` packages the existential abstract
model and its global non-realizability.

## Two-sided counterexample

The file also contains a two-sided example (`rogueC`, `rogueW`, `rogueE1`,
`rogueE2`, `rogueE3`) satisfying center, `E1`, and `E2` recurrences for every
integer time, with no realizing two-sided orbit. Its columns are

```text
c(t)=1  iff 1<=t;       W1(t)=1 iff t<0;
E1(t)=1 iff t<2;        E2(t)=1 iff 2<=t;
E3(t)=1 iff t<1.
```

Its finite white runs also have the required ratchet form, and it has no
isolated black center cell. The obstruction is at `E3`: actual `E2` equations
at times 0 and 1 force `E3(0)=1` and `E3(1)=0`, while Rule 30 at `E3(0)` forces
`E3(1)=1`. This shows that changing from forward to two-sided time does not
supply the missing east realizability hypothesis. The sharper projected spike
example above is the main result for the original forward-time coordinates.

## Exhaustive Python cross-checks

`seam_realizability.py` independently generates every abstract prefix of the
two displayed recurrences. For each one it enumerates every possible initial
east extension `E3(0)..E_{T+1}(0)` and replays Rule 30 exactly. The proved west
extension means no west enumeration is needed.

| horizon `T` | abstract prefixes | passing one-step `E2` test | east-realizable |
|---:|---:|---:|---:|
| 1 | 16 | 16 | 16 |
| 2 | 64 | 48 | 48 |
| 3 | 256 | 144 | 128 |
| 4 | 1024 | 432 | 320 |
| 5 | 4096 | 1296 | 800 |
| 6 | 16384 | 3888 | 1984 |

Thus the one-step `E2` test is insufficient from horizon 3. At horizon 7,
after imposing that test and existentially projecting auxiliary columns, 16
`(c,W1)` prefixes have no east realization. Eight of these have an auxiliary
assignment also passing the finite-prefix Laws-1/2 checker. For the spike pair
`c=W1=0010000`, there are 16 raw abstract auxiliary prefixes, three that also
pass the `E2` test and Laws 1/2, and zero realizable auxiliary prefixes. The
Lean theorem proves the stronger infinite statement, so these counts are a
cross-check rather than the basis of the proof.

## Repair and scope

* State seam laws as necessary consequences of an actual orbit, or quantify
  over complete finite Rule 30 cones. Do not call the displayed recurrences a
  complete transition system for realizable columns.
* The exact one-column extension condition is useful but only local. A global
  model must enforce compatibility at every farther-east column and then use
  an appropriate finite-to-infinite extension theorem.
* The source `GENERALIZATION.json` describes its protocol as a finite
  subgoal-selection diagnostic and its S1/S2 witnesses are full paired cones.
  The present counterexample does not allege that those scalar cone checks
  omitted local Rule 30 equations. It blocks the stronger interpretation of
  projected local paths/SCCs as infinite orbit realizations without a separate
  gluing argument.
* The counterexample does not refute a valid upper bound over a proved
  superset. It does show that “local Law 1/2 compatible” and “orbit
  compatible” are different notions, including on a center with a constant
  white tail.

## Verification artifacts

* `SeamRealizability.lean`: self-contained Mathlib development; every theorem
  has `#print axioms`; no `sorry` or `admit`.
* `seam_lean.log`: successful compilation and axiom report. Dependencies are
  only standard `propext`, `Classical.choice`, and `Quot.sound`; several local
  Boolean theorems use no axioms.
* `seam_realizability.py`: exhaustive finite checks and counterexample replay.
* `seam_checks.log`: successful Python output, including the tables above.

Commands run from this directory:

```bash
python3 seam_realizability.py
lean SeamRealizability.lean
```
