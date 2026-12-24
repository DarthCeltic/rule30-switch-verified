# Independent audit of Claim 3 (matrices, block products, endpoints)

## Verdict

1. **The displayed one-block inequality is true** for every $w,b\ge1$, with
   $q=339/250$, when $M$ means the single stated matrix $M_{w,b}$ acting on
   $v=(50,37)^T$. This is proved in `Claim3.lean` as `block_bound`.
2. **A stronger exact factor is true:**
   $$q_*=\sqrt[3]{62/25}=1.3535798904214014905\ldots<339/250.$$
   It is the least nonnegative uniform factor for these one-block inequalities
   at this fixed $v$. See `TighterFactor.lean`.
3. The one-block estimates **do telescope over full blocks**, because all
   matrices are nonnegative for $w\ge1$. `blocks_bound` proves this for an
   arbitrary finite list of pairs $(w,b)$, $w,b\ge1$.
4. **The actual Rule 30 counting conclusion remains conditional.** The task
   supplies no proof that these matrices are the exact/sound transfer matrices
   for the seam dynamics, no definition of the two states and no finalization
   from vector entries to prefix counts. Neither supplied source artifact
   contains the matrix derivation. The local Laws 1/2 alone do not establish
   that aggregation step.
5. Leading black runs and constant tails are easy to repair from the local
   rule. A terminal partial block must not be assigned the full-block count:
   with no following center bit, the last `W1` bit is free. This gives $2w$
   local candidates for terminal $0^w$, not $w+1$, and two for terminal $1^b$.
6. The numerical logarithms in the claim are correctly rounded:
   $$\log_2(339/250)=0.43935717847425684616\ldots,$$
   $$\frac{\log_2((3+\sqrt{13})/2)}4
     =0.43091974215416390740\ldots.$$
   Also $\log_2q_*=0.43678004020405017102\ldots$.

No result here solves or claims to solve Wolfram's Rule 30 Problem 1.

## Exact one-block calculation

Direct multiplication gives
$$M_{w,1}v=(37w+50,\ 37w+13)^T,$$
and, independently of $b\ge2$,
$$M_{w,b}v=(50(w+1),\ 50w)^T.$$
Thus the claim reduces to
$$\frac{37w+50}{50}\le q^{w+1},\qquad
  \frac{37w+13}{37}\le q^{w+1},$$
$$w+1\le q^{w+2},\qquad \frac{50w}{37}\le q^{w+2},$$
together with $q^{w+2}\le q^{w+b}$ for $b\ge2$. The second black-run
inequality really has denominator $37$; it does not follow from the first.

`Claim3.lean` proves these by ordinary induction. The white-left and
black-left inductions start at $w=2$ after checking $w=1$; the white-right
and black-right inductions start at $w=3$ after checking $w=1,2$. The step
only uses elementary rational inequalities. `blockMatrix_apply_white`,
`blockMatrix_apply_black`, and `block_bound` translate this into actual
Mathlib `Matrix.mulVec` statements, not a Python-only assertion.

A near-tight case (and the largest normalized ratio in the finite sweep below)
is $w=2,b=1$, component 1:
$$\frac{124}{50q^3}=\frac{38750000}{38958219}
  =0.9946553254911371\ldots<1.$$

### Tight fixed-vector one-block factor

At $w=2,b=1$, the first component forces $r^3\ge124/50=62/25$ for any
nonnegative uniform factor $r$. This is `qstar_necessary`. Conversely, all
four inequalities hold at $q_*^3=62/25$ by the same inductions
(`tight_white_left`, `tight_white_right`, `tight_black_left`,
`tight_black_right`). Useful exact certificates are
$$1.353^3=2.476813977<q_*^3=2.48<(339/250)^3,$$
$$(4/3)^3<q_*^3,\quad q_*^2>1.353^2>87/50,$$
$$q_*^4>1.353(2.48)=3.35544>124/37,$$
and the corresponding easy fifth-power check. Monotonicity in the exponent
handles every $b>2$. This tightness concerns only the displayed fixed-vector
one-block inequalities, **not** optimal products or optimal Rule 30 entropy.

## Products and the ambiguous notation $M$

Let $v$ have componentwise order and let each block satisfy
$M_jv\le q^{\ell_j}v$. Nonnegativity gives
$$M_k\cdots M_1v
 \le q^{\ell_1}M_k\cdots M_2v
 \le\cdots\le q^{\ell_1+\cdots+\ell_k}v.$$
`blocks_bound` formalizes this induction with `blocksLength` equal to the sum
of block lengths. No bound at an arbitrary vector is needed.

There is an important notational counterexample. If instead the claim means
$$M_{w,b}M_{w,1}v\le q^{w+b}v$$
with only one charged block exponent, it is false at $w=1,b=2$:
$$M_{1,2}M_{1,1}v=(174,87)^T,$$
whereas
$$q^3v=(38958219/312500,\ 1441454103/15625000)^T
 \approx(124.6663008,\ 92.253062592)^T.$$
The first component fails. This is `ambiguous_product_counterexample`.
Charging both block lengths is a different statement and is covered by the
telescoping theorem.

If the two vector entries count two terminal states, the full-block total is
at most $87q^L$ after $L$ charged ticks. That conclusion additionally needs
the stated counting interpretation and a proof that every compatible prefix
is represented in the automaton.

## What is needed for every center sequence

The following quantifiers and conventions must be explicit.

* The bound must be **per fixed center word**. Counting pairs
  `(center word, W1 prefix)` cannot have rate below one bit per tick, since
  there are already $2^N$ center words.
* One must prove that a white run of length $w$ followed by a black run of
  length $b$ has exactly the claimed transfer matrix (or a sound upper
  transfer matrix), including its action on the two east/west states.
  Law 1 concerns a complete white run with a known following black bit;
  Law 2 is a local event. Neither by itself proves this weighted automaton
  extraction or preserves its state correlations across consecutive blocks.
* The initial segment must justify $(50,37)^T$, and the last vector must be
  finalized into a scalar prefix count. Base lengths not covered by a full
  block need separate finite checks.
* A leading black run $1^b$ followed by white forces `W1 = 0^(b-1)1`, even
  without a preceding white run. An all-black tail forces `W1 = 0`. These
  facts follow from `black_center_forces` and `W1_zero_of_black_tail`.
* A white run makes `E1` nondecreasing because
  $E1(t+1)=E1(t)\lor E2(t)$. On a white-to-white tick, `W1=E1`; on the last
  white tick before black, `W1=not E1`. Consequently a complete run gives
  the $w+1$ seam-level words
  $$0^{w-1}1,\qquad 0^a1^{w-1-a}0\quad(0\le a<w).$$
* If the observed word ends in $0^w$ and no next center bit is supplied, the
  first $w-1$ `W1` bits form a nondecreasing word and the last is arbitrary:
  at most $2w$ words. For terminal $1^b$, the first $b-1$ bits are zero and
  the last is arbitrary: at most two. If the next center bit is known, this
  extra freedom disappears. Thus center-word length versus `W1` length must
  be stated to avoid an off-by-one error.
* An infinite white tail has nondecreasing `W1`, proved by
  `monotone_W1_of_white_tail`; an infinite black tail has zero `W1`. These
  constant cases do not require a matrix bound.

With those repairs, complete blocks plus a terminal partial block change only
the constant in an $O(q^N)$ estimate. Without the unproved matrix extraction,
initialization and finalization, the displayed algebra alone does not prove
that estimate for actual Rule 30 orbits.

## Sharp `0001` asymptotic

For `0001`, $w=3,b=1$ and
$$A=M_{3,1}=\begin{pmatrix}1&3\\1&2\end{pmatrix},\qquad
 \chi_A(\lambda)=\lambda^2-3\lambda-1.$$
Set $\rho=(3+\sqrt{13})/2$ and $\sigma=(3-\sqrt{13})/2$. Then $\rho>1$ and
$|\sigma|<1$, with eigenvectors $(3,\rho-1)^T$ and $(3,\sigma-1)^T$.
`Sharp0001.lean` proves both eigen-identities. It also proves
$$v=au_\rho+bu_\sigma,\qquad
 a=\frac{25+86/\sqrt{13}}3>0,\quad
 b=\frac{25-86/\sqrt{13}}3>0.$$
Therefore
$$A^nv=a\rho^nu_\rho+b\sigma^nu_\sigma.$$
For example, the component sum is
$$S_n=a(\rho+2)\rho^n+b(\sigma+2)\sigma^n.$$
Since $a(\rho+2)>0$ and $|\sigma/\rho|<1$,
$S_n\sim a(\rho+2)\rho^n$, so
$$\lim_{n\to\infty}\frac{\log_2S_n}{4n}
 =\frac{\log_2\rho}{4}=0.43091974215416390740\ldots.$$
This confirms the sharp rate under the same two-state matrix interpretation;
it does not independently prove the Rule 30 automaton extraction. The final
elementary limit rewrite is given here, while the spectral input and positive
coefficient decomposition are checked in Lean.

## Finite cross-checks

`claim3_audit.py` uses exact `Fraction` arithmetic and produced
`claim3_audit_results.json`:

* 10,000 one-block cases ($1\le w\le250$, $1\le b\le40$), both components;
* 168,420 products of one through four blocks, checked against the summed
  exponent;
* exact seam-level candidate sets for $w=1,\ldots,12$: complete white $w+1$,
  terminal partial white $2w$, terminal partial black $2$;
* exact ambiguous-product counterexample and rational cube certificates;
* high-precision decimal logarithms and spectral residuals.

The finite tests corroborate but are not used as the proof of the infinite
matrix statements; those are inductive Lean proofs.

## Remaining survivor gap (why entropy is not enough)

Even a uniform theorem “every fixed center word has at most $Cq^N$ compatible
`W1` prefixes,” with $q<2$, does **not** exclude one exceptional infinite
`W1` ray for one exceptional center sequence. A singleton survivor has one
prefix per length and is consistent with that bound; it has measure zero and
contributes nothing to exponential growth. Likewise a finite-support initial
condition could produce an isolated orbit without changing any positive-rate
entropy estimate.

Closing that gap requires a different theorem: a sideways
extension/gluing or “impedance-matching” argument that propagates finite
failure along the relevant cone, or an equivalent compactness argument that
rules out every infinite path in the exceptional fiber. Finite projected SCC
graphs and independently witnessed finite edges do not provide this global
extension theorem. Entropy below $0.44$ bits/tick is therefore not, by itself,
a proof that no measure-zero finite-support/singleton survivor remains.

## Formal artifact inventory

* `Claim3All.lean`: all four Lean files combined into one self-contained file;
  `Claim3All_compile.log` records its successful compilation and 48 axiom reports.
* `Claim3.lean`: original rational bound, matrix evaluation, nonnegativity,
  arbitrary full-block telescoping, ambiguous-product counterexample.
* `TighterFactor.lean`: exact cube root, necessity and all four tighter
  infinite scalar bounds.
* `SeamEndpoints.lean`: exact Boolean seam forcing, white-tail monotonicity,
  black-tail forcing.
* `Sharp0001.lean`: eigenvalues/eigenvectors, $\rho>1$, $|\sigma|<1$, and the
  positive initial eigen-decomposition.

Every Lean theorem/lemma has a `#print axioms` command. The compiled output
uses only `propext`, `Classical.choice`, and `Quot.sound`; there are no
`sorry` declarations or added axioms.
