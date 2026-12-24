# Seam audit of Claims 1 and 2 (member m2, direction d1)

Scope: exact local Rule 30 seam dynamics at the center and first east cell.
We do **not** claim anything about Wolfram Rule 30 Problem 1 (Q1), about the
matrix/entropy bound of Claim 3, or about the S1/S2 quotient of Claim 5.

Notation and seam identities (all in `ℕ` time, booleans `0/1`):

`c(t)=x(t,0)`, `W1(t)=x(t,-1)`, `E1(t)=x(t,1)`, `E2(t)=x(t,2)`,
`F(l,c,r)=l XOR (c OR r)`.

```
c(t+1)  = W1(t) XOR (c(t) OR E1(t))        (C)
E1(t+1) = c(t)  XOR (E1(t) OR E2(t))       (E)
```

Both identities follow by specializing `x(t+1,i)=F(x(t,i-1),x(t,i),x(t,i+1))`
at `i=0` and `i=1`. They are formalized in `SeamAudit.lean` (`SeamEqs`).

## Claim 1

Statement audited:

> On a white run `c(t)..c(t+w-1)=0`, `c(t+w)=1`, `w≥1`:
> `E1(t)≤...≤E1(t+w)`, forcing
> `W1(t)≤...≤W1(t+w-2)≤¬W1(t+w-1)`, allegedly at most `w+1`
> valid `W1` strings of length `w`.

### Verdict

The monotonicity, the bounds on `W1`, and the `w+1` count are **true** as
local necessary conditions, with two wording caveats:

1. For `w=1` the displayed chain `W1(t)≤...≤W1(t+w-2)≤¬W1(t+w-1)` has an
   empty left block and must not be read as `W1(t)≤¬W1(t)`. That latter
   inequality is false for a valid local solution with `W1(t)=1`:
   `c(t)=0, c(t+1)=1, W1(t)=1, E1(t)=0`, and `E1(t+1)=1` via `E2(t)=1`.
   The correct statement for `w=1` is: no restriction on the single bit
   `W1(t)`, hence exactly `2 = w+1` words.
2. The chain is stated for `w≥2`; equivalently, in the finite encoding below
   no condition is imposed when `w=1`. For all `w≥1` the count `w+1` is exact
   locally (see `audit_claims12.py`, `w=1..12`).

### Proof (all local; no east-side hypothesis beyond (E))

On every white step `c(s)=0`, (E) gives `E1(s+1)=E1(s) OR E2(s) ≥ E1(s)`.
By induction on the run, `E1(t)≤...≤E1(t+w)`.

For `i≤w-2`, both `c(t+i)=0` and `c(t+i+1)=0`, so (C) gives
`W1(t+i)=E1(t+i)`. For the last step, `c(t+w-1)=0` and `c(t+w)=1`, so (C)
gives `W1(t+w-1)=¬E1(t+w-1)`, i.e. `¬W1(t+w-1)=E1(t+w-1)`. Hence
`W1(t+i)=E1(t+i)` for `i≤w-2` is nondecreasing and
`W1(t+w-2)=E1(t+w-2)≤E1(t+w-1)=¬W1(t+w-1)` (with the `w=1` convention
above). Nothing about times before `t` or after `t+w`, and nothing about
`E2(t),...,E2(t+w-1)` beyond `0/1` values, was used.

### Why `w+1` (exact count)

For `w≥2`, the equivalent necessary condition is:
the prefix `W1(t)..W1(t+w-2)` is nondecreasing (length `w-1`) and its last
bit satisfies `W1(t+w-2)≤¬W1(t+w-1)`.

A nondecreasing binary word of length `w-1` is `0^j 1^{w-1-j}` for a unique
`j∈{0,...,w-1}`. For `j≤w-2` the prefix ends in `1`, so the final bit must
be `0` (one choice each: `w-1` words). For `j=w-1` (all-zero prefix) the
final bit is free (`2` choices). Total `(w-1)+2 = w+1`. For `w=1` the
prefix is empty and the last bit is free: `2=w+1`.

This is sharp for the local seam system: every one of these `w+1` words is
realized by some `E1,E2`. A direct construction is: set
`E1(t+i)=W1(t+i)` for `i≤w-2`, `E1(t+w-1)=¬W1(t+w-1)`,
`E1(t+w)=E1(t+w-1)`, and choose `E2` at each step (possible because `E1` is
nondecreasing); Python exhaustively verifies realizability for `w≤12`.
Moreover, for `w=1..6`, enumerating all initial Rule 30 rows on `[-w,w]`
(finite support/zero outside) shows all `w+1` words occur in genuine
full-line Rule 30 evolutions with center `0^w 1` (see the
`full_ca_realizable` block in `audit_claims12.py` and
`audit_results.json`). Thus `w+1` is sharp even under the full CA rule for
these widths; the Lean theorem proves the general upper bound for all `w`.

### Formal Lean conclusion

`SeamAudit.lean` proves, with zero `sorry` and only standard axioms:

* `white_run_W1_chain`: the exact chain from the Claim 1 hypotheses.
* `chainOk_of_white_run`: the word `W1(t),...,W1(t+w-1)` satisfies the finite
  predicate `ChainOk`.
* `exists_cand_of_chainOk`, `chainOk_card_le`, `chainOk_finset_card_le`:
  any finite word satisfying `ChainOk` lies in an explicit set of at most
  `w+1` candidates, hence there are at most `w+1` such words.
* `compatible_W1_card_le`: any finite set of length-`w` west words compatible
  with a Rule 30 seam orbit whose center starts with a white run `0^w 1` has
  cardinal at most `w+1`.

Edge `w=0` is handled separately in `compatible_W1_card_le` (there is only
one word of length 0). The Python script `audit_claims12.py` exhaustively
enumerates the local assignments for `w=1..12` and records counts `w+1` in
`audit_results.json`.

## Claim 2

Statement audited:

> If `c(tB-1)=0`, `c(tB)=1`, `c(tB+1)=0` and `W1(tB-1)=0`, then
> `E1(tB-1)=1`, `E1(tB)=1`, `E1(tB+1)=0`, forcing
> `W1(tB+1)=c(tB+2)`.

### Verdict

**True**, with one indexing caveat: since time is `ℕ` and `tB-1` appears,
the literal statement requires `tB≥1`. Re-indexing by `s=tB-1≥0` removes
the subtraction and is what is formalized.

Additionally, the hypotheses force an extra bit not mentioned in the claim:
`W1(tB)=1`. No `E2` hypothesis is needed; `E2` is arbitrary.

### Proof

Put `s=tB-1`. With `c(s)=0, c(s+1)=1, c(s+2)=0, W1(s)=0`:

* `c(s+1)=W1(s) XOR (c(s) OR E1(s)) = 0 XOR (0 OR E1(s)) = E1(s)`, so
  `E1(s)=1`.
* `E1(s+1)=c(s) XOR (E1(s) OR E2(s)) = 0 XOR (1 OR E2(s)) = 1`.
* `E1(s+2)=c(s+1) XOR (E1(s+1) OR E2(s+1)) = 1 XOR (1 OR E2(s+1)) = 0`.
* `c(s+3)=W1(s+2) XOR (c(s+2) OR E1(s+2)) = W1(s+2) XOR (0 OR 0)
  = W1(s+2)`, so `W1(s+2)=c(s+3)`, i.e. `W1(tB+1)=c(tB+2)`.

For the extra bit:
`c(s+2)=W1(s+1) XOR (c(s+1) OR E1(s+1)) = W1(s+1) XOR (1 OR 1)
= ¬W1(s+1)`, and `c(s+2)=0`, so `W1(s+1)=1`.

### Hypothesis necessity (finite exhaustive check)

`audit_claims12.py` enumerates all 12 relevant local Boolean variables
(`c0..c3,w0..w2,e0..e2,f0,f1`) satisfying (C),(E) on the three relevant
steps. There are 128 seam solutions; under all four hypotheses exactly 8
remain, all satisfying the conclusion and `w1=1`. Dropping each hypothesis
admits explicit counterexamples to the full conclusion:

| dropped hypothesis | counterexamples | sample local assignment that breaks it |
|---|---:|---|
| `c0=c(tB-1)=0` | 16 / 24 | `c0=1,c1=1,c2=0,c3=0,w0=0,w1=1,w2=0,e0=0,e1=0,e2=0,f0=1,f1=1` (`e0=0`) |
| `c1=c(tB)=1` | 8 / 16 | all twelve local bits `0` (`c1=0`, `e0=0`) |
| `c2=c(tB+1)=0` | 8 / 16 | `c0=0,c1=1,c2=1,c3=0,w0=0,w1=0,w2=1,e0=1,e1=1,e2=0,f0=0,f1=0` (`w2≠c3`) |
| `w0=W1(tB-1)=0` | 8 / 16 | `c0=0,c1=1,c2=0,c3=0,w0=1,w1=1,w2=0,e0=0,e1=0,e2=0,f0=0,f1=1` (`e0=0`) |

Here `c0..c3` are times `tB-1..tB+2`, `w0..w2` are

`W1(tB-1..tB+1)`, `e0..e2` are `E1(tB-1..tB+1)`, and `f0,f1` are
`E2(tB-1),E2(tB)`. In the row dropping `c2`, the three `E1` values are still
forced; only the final `W1(tB+1)=c(tB+2)` fails. The machine-readable detail
is in `audit_results.json`.

Formal statement: `SeamAudit.lean` proves `claim2_switch` with `s=tB-1`,
including the extra `W1(s+1)=1`; all axioms printed are standard
(`propext`, `Classical.choice`, `Quot.sound`, plus the axiom-free helper).

## Edge cases relevant to later Claims 3–5 (observations from the same seam)

* **Partial blocks / arbitrary surrounding center:** Claim 1's proof only
  reads `c(t),...,c(t+w)`, and `t` may be `0`; no negative time or prefix
  hypothesis is used. Claim 2 reads `c(tB-1)..c(tB+2)` and `W1(tB-1)`;
  hence at a block boundary it requires both the preceding center bit and
  the preceding west bit to lie inside the available window, and `tB≥1`.
  For a partial block missing either end, neither Law can be applied until
  those cells are supplied.
* **Leading black:** a first black at time `0` gives `tB=0` in Claim 2's
  literal indexing and therefore cannot use `W1(tB-1)`; the `s=tB-1`
  version starts at `tB=1`, so no issue arises.
* **Constant zero center tail:** if `c(s)=0` for all `s≥t`, then (E) makes
  `E1` nondecreasing and (C) gives `W1(s)=E1(s)` for all `s≥t` (since
  `c(s+1)=0` as well). Thus every length-`L` prefix `W1(t..t+L-1)` is a
  nondecreasing binary word, again at most `L+1` possibilities, and
  infinitely many prefixes force at most one `0→1` switch in the whole tail.
  Claim 1's terminal-black step is not needed for this conclusion; its
  `w+1` local count is not a bound that depends on a later black.

## Files

* `.ultramath/smy10vffr/m2/SeamAudit.lean` — compiled Lean 4 + Mathlib file;
  run `lean SeamAudit.lean` (exit 0). Contains `#print axioms` for every
  theorem and no `sorry`.
* `.ultramath/smy10vffr/m2/audit_claims12.py` — exhaustive local Python
  audit; writes `audit_results.json`.
* `.ultramath/smy10vffr/m2/audit_results.json`, `lean_output.txt`,
  `audit_output.txt` — machine outputs.
* `.ultramath/smy10vffr/m2/verify.sh` — reruns Lean and Python checks and
  rejects `sorry`/`admit`/`axiom` tokens or `sorryAx`.

## What this establishes and what remains open

Claims 1 and 2 are valid finite local consequences of the Rule 30 seam
equations, with the indexing/`w=1` caveats above. This audit does **not**
prove the claimed global `O((339/250)^N)` compatible-prefix bound, the
matrices of Claim 3, the S1/S2 infinite-orbit claims of Claim 5, or Q1;
those require separate arguments from the other directions. In particular,
a finite local bound of `w+1` west words per white run is only one input to
the entropy/prefix count and does not by itself address finite-support or
measure-zero survivors.
