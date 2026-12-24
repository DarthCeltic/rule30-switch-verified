# Adversarial Rule 30 switch-mechanism audit

## Bottom line

Claims 1 and 2 are valid local seam laws, with a genuine `w = 1` indexing
caveat and an extra forced bit in Claim 2. The Claim 3 matrix inequality and
its projected-prefix counting consequence are valid when the matrices are used
in the correct **backward-suffix orientation**. Claim 4 needs a material Rule
210 repair. Claim 5 has a valid finite-graph dichotomy, but the displayed
pointwise `iff` is false, the SCC2 word needs a phase convention, and Kopra's
width-two theorem applies only after adding its **number-like/left-edged
configuration** hypothesis.

**No result here solves Wolfram Rule 30 Problem 1 (Q1), Q001, or the sideways
infinite-orbit lifting problem.** The source `GENERALIZATION` files are finite
projected diagnostics; they do not contain the prompt's Claims 1–4 or its
infinite-orbit strengthening of Claim 5.

## Verification artifacts

The release run completed with exit status 0: **19 Lean modules**, **572 axiom
reports**, and all Python/C++ checks. The final lines are
`PASS: 572 axiom reports contain only standard axioms; every declaration is
printed; no proof placeholders or native_decide` and
`ALL VERIFICATION CHECKS PASSED`.

- `verify.sh` rebuilds every Lean module afresh in dependency order with
  `autoImplicit=false`, then reruns the Python/C++ checks. The tested VM
  toolchain is Lean 4.37.0 with its installed Mathlib snapshot.
- `lean/` contains standalone Lean 4 + Mathlib proofs. Every theorem/lemma has
  a `#print axioms` command. There are no `sorry`, `admit`, user-declared
  axioms, `native_decide`, or reduction-oracle axioms. Printed dependencies are
  only `propext`, `Classical.choice`, and `Quot.sound`, or subsets thereof.
- `logs/` contains the axiom reports and finite-check outputs.
- `reports/` contains the detailed independent audit reports.
  `reports/Portability.md` records the Mathlib/core dependency split and exact
  Rule30PrizeKit/Prove2Me integration steps, explicitly marking those two
  external toolchain builds as unrun.
- `python/audit_artifacts.py` reproduces every stored numerical table in the
  supplied JSON/MD. `python/audit_generalization.py` is a second, independent
  NumPy Boolean replay of the principal cone tables.

The supplied file hashes are:

```text
GENERALIZATION.json  76017aa8d11c14623c1c0010a405d062cc36f6535f77879c3bed4e9ce74e3e21
GENERALIZATION.md    8aa1252e1fae1fbf717c940a44e1974cdd9410f31bcc27b71012cdf0ff37b639
```

All word sweeps, S1/S2 graphs and witnesses, S2 width sweep, S1 R16–R24
survivors, all 160 R24 triangle rows, and the Markdown tables reproduced
exactly. `RESULTS.json` and `generalization.py` were not supplied, so the R68
hash comparison, the announced canonical digest, and the original runtime and
MathCase metadata remain provenance assertions, not independently verified
facts.

## 1. White-run monotone ratchet — verified with an edge repair

For a white run $c(t)=\cdots=c(t+w-1)=0$ followed by $c(t+w)=1$,

$$E_1(t)\leq\cdots\leq E_1(t+w).$$

Before the last white tick, $W_1=E_1$; at the last white tick,
$W_1=\neg E_1$. Thus the displayed west chain is valid for $w\geq2$. For
$w=1$ there is no penultimate west bit: it must not be read as the impossible
$W_1(t)\leq\neg W_1(t)$. Both one-bit words are allowed.

`lean/Claim1.lean` proves membership in an explicit candidate set and
`candidateSet_card`: there are **exactly** $w+1$ abstract ratchet words.
Consequently every actual orbit has at most $w+1$ compatible west words on
that run. `lean/SeamAudit.lean` independently proves the corresponding finite
set cardinal upper bound. Python exhaustively checks the local seam model for
$w\leq12$ and full finite Rule 30 cones for $w\leq6$; the second independent
checker covers $w\leq8$ and the abstract set through $w=16$.

For a constant-zero tail, the same argument gives a nondecreasing west tail
and at most $L+1$ length-$L$ prefixes. No terminal black bit is needed for
that tail bound. The actual all-zero and alternating fixed rows also show why
global east lifts must not be confused with this local count.

## 2. Isolated-black discharge relay — verified, with lookahead explicit

Put $s=t_B-1$. From $c(s)=0,c(s+1)=1,c(s+2)=0$ and $W_1(s)=0$, the seam
identities prove

$$E_1(s)=1,\quad E_1(s+1)=1,\quad E_1(s+2)=0,
  \quad W_1(s+2)=c(s+3).$$

Hence $W_1(t_B+1)=c(t_B+2)$ exactly as claimed. They also force the additional
bit $W_1(t_B)=1$. No hypothesis on $E_2$ or on an infinite east ray is used.

`lean/Claim2.lean` proves both the local and sequence versions and handles the
natural-number indexing. At $t_B=0$, the literal antecedent is vacuous because
truncated $t_B-1=0$ would require the same center bit to be both zero and one.
For a finite-prefix application, $c(t_B+2)$ is necessary lookahead; it cannot
be dropped. Exhaustion gives eight local solutions, and both possible common
values of $W_1(t_B+1)=c(t_B+2)$ have genuine finite-support orbit witnesses.

## 3. Matrices and universal actual/projected-prefix bounds

### Matrix inequality and orientation

For $v=(50,37)^T$ and $r=339/250$, `matrix_bound` in `lean/Claim3.lean` proves

$$M_{w,b}v\leq r^{w+b}v\qquad(w,b\geq1)$$

componentwise over $\mathbb Q$. The matrices are exact **row** transitions for
the free/restricted $E_1$-projection states. The column inequality is therefore
for backward suffix weights (or the transposed forward convention). It is not
a forward row-vector invariant:

$$(50,37)M_{3,1}=(87,224),\qquad 224>r^4\,37.$$

`forward_row_bound_fails` records this orientation counterexample.

The tighter certificate in `lean/TighterBound.lean` proves

$$M_{w,b}v\leq (88/65)^{w+b}v,\qquad 88/65<339/250.$$

More strongly, `lean/Claim3All.lean` proves that the exact least nonnegative
uniform factor for this fixed-vector one-block family is
$q_*=(62/25)^{1/3}=1.3535798904\ldots$, with necessity as well as all four
infinite scalar bounds. Numerically,
$\log_2(88/65)=0.4370638056$ and $\log_2q_*=0.4367800402$, compared with
$\log_2(339/250)=0.4393571785$. These optimize only the displayed
fixed-vector one-block inequalities, not the Rule 30 joint spectral radius.

### Every center sequence, including tails and boundaries

`lean/Claim3Wrapper.lean` now contains the complete formal wrapper. Its
`Decomp` structure decomposes `c 0 ... c N` into leading blacks, positive
complete white/black blocks, and a `done`, pure-white, or white/black partial
tail. `CenterWord`, `LeadAt`, `BlockAt`, and `BlocksAt` expose the exact bit
positions. In particular, every completed block has a following white bit;
the all-black `done true` case is permitted only when there are no completed
blocks. The chronologically ordered `processEntries` NFA uses the same block
matrices, with `processEntries_matrix` and `nfaEntries_matrix` giving its exact
count identity. This explicit ordering matters for actual-orbit inclusion,
not just for the numerical upper bound.

For partial tails, `tailWords_length_le` gives at most $T+1$ completions.
`uniform_block_tail_bound` proves $T+1\leq2(339/250)^T$ and the generic
$100/37$ estimate at base $339/250$;
`uniform_block_tail_bound_tight` proves the corresponding complete
product-and-tail estimate at base $88/65$.

`actual_block_mem`, `actual_processEntries_mem`, and `actual_tail_mem` carry a
realized word and its mode invariant through an actual Rule 30 orbit.
`actual_mem_projected` needs center agreement only through the required
lookahead tick $N$ and proves inclusion of the actual trace in the explicit
projected set. Consequently the main actual-orbit bounds are

$$\#\mathrm{actualW1Prefixes}(c,N)\leq
  \frac{100}{37}\left(\frac{88}{65}\right)^N,$$

and, when only $c(0),\ldots,c(N-1)$ are fixed and $c(N)$ is free,

$$\#\mathrm{FinitePrefixW1Prefixes}(c,N)\leq
  \frac{200}{37}\left(\frac{88}{65}\right)^N.$$

These are respectively `universal_W1_prefix_card_bound` and
`universal_W1_prefix_card_bound_finite_prefix`. The finite-prefix set is a
filter of the union of the two lookahead-bit projections, and
`actualTrace_mem_finitePrefix` proves that every actual orbit with the stated
finite center prefix belongs to it. The original constants are retained as
`universal_W1_prefix_card_bound_base_339_250` and
`universal_W1_prefix_card_bound_finite_prefix_base_339_250`, with the same
numerators and base $339/250$.

Thus the proved necessary-projection rate is
$\log_2(88/65)\approx0.437064<0.44$ bits/tick; the older bound has rate
$\log_2(339/250)\approx0.439357<0.44$. These are upper bounds, not exact counts
of full east-west orbits. The projection is strictly larger than the
orbit-compatible set: `lean/SeamRealizability.lean` gives an infinite forward
abstract seam trajectory satisfying Laws 1/2 whose spike pair
`c = W1 = 0010000` cannot occur in any Rule 30 orbit.

The center decomposition and NFA counts are also checked against exhaustive
enumeration for every center prefix through length 10, random prefixes through
length 40, and every matrix row for $w\leq7,b\leq6$.

### The `0001` asymptotic

For the periodic family $(0001)^\infty$, `lean/Claim3.lean` proves the count
recurrence

$$a_0=1,\ a_1=4,\qquad a_{k+2}=3a_{k+1}+a_k,$$

its closed form, and the exact entropy limit

$$\lim_{k\to\infty}\frac{\log_2a_k}{4k}
 =\frac{\log_2((3+\sqrt{13})/2)}4
 =0.430919742154\ldots.$$

This is exact for the `0001` family. It is **not yet a proof of the stronger
joint-spectral-radius assertion that no other center sequence has a larger
rate**. The Pareto search through total block length 80 is supporting finite
evidence only.

## 4. Four-rule separation — Rule 210 needs repair

`lean/Claim4Audit.lean` verifies the exact local formulas:

- Rules 90 and 150 are left- and right-permutive. Arbitrary center and west
  rays determine coherent east and west extensions, so every center prefix has
  all $2^N$ west prefixes: exactly 1 bit/tick.
- On a white center, all four rules give $c'=W_1\oplus E_1$. Their different
  east-one dynamics create the separation.
- Rule 30 gives $E_1'=E_1\lor E_2$, hence the ratchet and zero asymptotic
  white-run rate.

Rule 210 gives $E_1'=\neg E_1\land E_2$. The no-`11` law is directly on $E_1$,
and the Fibonacci count $\mathrm{Fib}(w+2)$ is exact only for the relaxed local
model with free $E_2$. It is not an exact full-orbit characterization of
$W_1$:

1. The terminal west bit is complemented. Center `0001` with `W1=011` is
   locally valid, so a blanket no-`11` statement on the whole west word is
   false.
2. `rule210_unextendable_1000` proves that center `00001`, `W1=1000` cannot
   occur in any full Rule 210 orbit, although its induced `E1=1001` passes the
   relaxed no-`11` test.

A general frontier induction in `reports/Claim4Independent.md` sharpens the
full-orbit upper bound: after $E_1(t)=1$, every odd-offset successor is zero,
so all ones have one temporal parity. Hence the full west-word count is at most

$$P(w)=2^{\lceil w/2\rceil}+2^{\lfloor w/2\rfloor}-1,$$

also after the terminal last-bit flip, with asymptotic rate at most $1/2$
bit/tick. Lean proves the key $E_1(t)=1\Rightarrow E_1(t+3)=0$ obstruction
and the exact seam counts; the general parity induction is a checked report
proof, not a new all-$w$ Lean theorem. Complete cones prove equality with the
parity-family set for every $w\leq8$ under both endpoint conventions; no
general sufficiency claim is made. Independent finite east-cone counts through
$w=18$ agree with the same formula. The qualitative separation survives;
“only a no-`11` Fibonacci constraint” is not a tight full-orbit statement.

## 5. Q001 / S2 reduction — graph theorem valid, prompt needs three repairs

The exact S2 graph has eight vertices and fourteen edges. Its four-state SCC1
is closed; every edge from outside the two-state SCC2 goes into SCC1. Thus an
actual infinite orbit with center $(001)^\infty$, whose block states project
to this graph, satisfies

$$\text{eventually SCC1}\quad\lor\quad\text{permanently SCC2}.$$

`projected_path_dichotomy` in `lean/Claim5.lean` proves this for projected
paths. It does not assert the converse construction of an orbit from an
arbitrary graph path.

### Repair A: the fixed-block `iff` is false

SCC2 state `0110011` has temporal west trace `0111`, so it satisfies
$W_1(3m)=0$ and $W_1(3m+2)=1$ without belonging to SCC1. A concrete valid
cone is west mask 230, east mask 112. The repaired equivalence is

$$\text{eventually SCC1}
 \iff W_1(3m)=0\quad\text{for every sufficiently large aligned }m.$$

This is `eventually_scc1_iff_eventually_w0`.

### Repair B: SCC2 phase matters

The unique SCC2 block traces are:

```text
0110011 -> 1101001 : 0111
1101001 -> 0110011 : 1010
```

Starting at `0110011` forces $(011101)^\infty$; starting at `1101001` forces
the rotation $(101011)^\infty$. Both have primitive period six. Lean proves
both complete six-tick patterns.

### Repair C: Kopra needs number-like/left-edged rows

Kopra's Theorem 3.5 applies to $x\in N(\Sigma)$: nonzero configurations with
a left edge, as specified by Definition 2.4. It says their width-two adjacent
trace is not eventually periodic. SCC2 would make the adjacent
$(W_1,c)$-trace period six, so **for a number-like initial row** the SCC2
alternative is impossible and the reduction to eventual SCC1 follows.
`eventually_scc1_of_not_permanent_scc2` makes this conditional step explicit.

For arbitrary bi-infinite rows, that application of Kopra is unjustified. The
SCC2 cycle has a proved infinite west-half-line lift, but no full east/global
lift was found. Explicit spatial-period-12/time-period-3 orbits realize SCC1
self-loops and show that projected cycles can sometimes glue; they do not lift
SCC2 or settle Q001.

Primary source: J. Kopra,
[Rapid left expansivity preprint, Definition 2.4 and Theorem 3.5](https://arxiv.org/pdf/2202.13809),
published in *Theoretical Computer Science* 946 (2023), 113668,
[doi:10.1016/j.tcs.2022.12.018](https://doi.org/10.1016/j.tcs.2022.12.018).

## 6. Why $<0.44$ bits/tick does not exclude a singleton survivor

Let $p_N$ be the number of compatible west prefixes for a fixed center and
take either proved base, $a=88/65<2$ or $a=339/250<2$. A bound
$p_N\leq Ca^N$ gives, under fair independent Bernoulli
bits,

$$\Pr(\text{compatible infinite west})\leq \frac{p_N}{2^N}
 \leq C(a/2)^N\longrightarrow0.$$

This is a **measure-zero** conclusion under that sampling model, not an
emptiness conclusion. A named center can belong to the exceptional set.

`lean/EntropyGap.lean` proves explicit countermodels:

- a joint center/west compatibility relation with exactly one joint prefix at
  every length and an infinite survivor;
- an arbitrary-center relation with one west prefix per length and a survivor
  in every fiber;
- a compact, shift-invariant subshift of sequences with at most one black
  cell, which has infinitely many finite-support points and exactly $N+1$
  prefixes of length $N$.

`lean/Gap.lean` independently proves König compactness and gives a tree with
one word at every level and a unique infinite branch. It also gives a projected
self-loop with independently existential local witnesses but no coherent
infinite lift.

Consequently the remaining Rule 30 gap requires at least one of:

1. a finite obstruction $p_N=0$ for the named center;
2. a sideways impedance-matching/amplification theorem producing coherent
   joint east-west cones, enough to contradict the counting bound;
3. an invariant or exceptional-set argument excluding the named center.

Independent S2 edge witnesses do not supply coherent overlaps or a full orbit.
The projected spike counterexample makes the same point locally: even three
seam recurrences and Laws 1/2 admit data with no east realization. The
left-front proof in `lean/Rule30Orbits.lean` excludes nonzero left-bounded
*temporally periodic* rows, but that separate fact does not close the general
finite-support/singleton or Q1 problem.

## Additional finite checks

- Every stored `GENERALIZATION` numerical table reproduced exactly.
- Exact matrix/NFA comparisons and rational inequalities passed; both the
  tighter product/tail bound and the actual-orbit inclusion wrappers were
  checked in Lean, with exact rational arithmetic cross-checks in Python.
- Rule 210 full east-cone counts checked through $w=18$.
- All spatial rings through period 20 and temporal SFTs through period 10 were
  independently replayed; the explicit SCC1 lifts passed.
- As an unrelated finite-prefix sanity check only, the single-seed center was
  replayed exactly through 1,048,576 ticks (524,976 ones). Its first 100,001
  bits match the supplied OEIS data. This is not density or Q1 evidence beyond
  that finite prefix.
