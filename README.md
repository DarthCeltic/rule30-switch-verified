# Rule 30 switch-mechanism audit package

Lean 4 proofs and finite checks about the centre column of the Rule 30 cellular
automaton and its two neighbouring columns.

**This package does not solve Wolfram's Rule 30 Problem 1.** The audit says so in
its own bottom line, and so does every report in `reports/`. Read `AUDIT.md` first.

## New companion proofs

[**MathCase on GitHub**](https://github.com/DarthCeltic/MathCase) · [Project site](https://darthceltic.github.io/mathcase/) · [Rule30PrizeKit PR #910](https://github.com/WolframInstitute/Rule30PrizeKit/pull/910)

[Read and replay six Lean 4.35.0 chapters](prizekit/README.md). Start with the seven-bit example that saves two extra white ticks, or the proof of exactly when a Rule 90 exterior first changes the Rule 30 center. These partial results use the Wolfram Institute kit. The original Mathlib audit below has its own verification instructions.

## What is in it

- `AUDIT.md`: the audit of five claims, with the repairs each one needed.
- `lean/`: 19 Lean 4 files. They build against Mathlib.
- `logs/`: the axiom printouts and the outputs of the finite checks from the release run.
- `python/`: the finite checks (Python, and one C++ file).
- `reports/`: one report per claim or topic.
- `verify.sh`: the script the release run used.
- `SHA256SUMS`: SHA-256 of the 91 files above.

## What the Lean files state

- Two local laws that hold on every Rule 30 orbit: on a run of white centre cells
  the east neighbour can only go from white to black, and an isolated black centre
  cell forces the next west bits.
- A counting bound: for a fixed centre column of a Rule 30 orbit, the number of
  west-neighbour prefixes of length N that occur is at most (100/37) * r^N, with
  r = 339/250 and with the tighter r = 88/65. The top statements are
  `universal_W1_prefix_card_bound` and `actualTrace_mem_actualW1Prefixes` in
  `lean/Claim3Wrapper.lean`. Read them together: the first bounds a set, the second
  says every orbit's west prefix lies in that set.
- Comparisons with rules 90, 150 and 210, a finite-graph statement for the centre
  word `001` repeated, and counter-models showing why a counting bound of this kind
  does not by itself exclude a single surviving sequence.

## What it does not show

- It does not show that the centre column of the single-cell start is non-periodic.
- A counting bound below one bit per step makes compatible west columns rare. It
  does not make them absent. `reports/EntropyGap.md` and `reports/Gap.md` say why.
- No statement here is claimed to be new. The section "Prior work and overlap"
  below lists results in the public Rule 30 prize kit that cover the same ground,
  one of them with a sharper bound.

## Checking it

Check the files:

    sha256sum -c SHA256SUMS

Rebuild the proofs: `verify.sh` needs `lean` with Mathlib on `LEAN_PATH`.
The release run used Lean 4.37.0 with the Mathlib installed beside it
(`reports/Portability.md`). The package does not record that Mathlib's commit,
and no toolchain file is included. The files were not built with the prize kit's
toolchain (Lean 4.35.0) or any other.

Known limits of `verify.sh` as shipped:

- Four Python checks (`audit_generalization.py`, `audit_artifacts.py`,
  `verify_periodic.py`, `entropy_gap_checks.py`) read two input files,
  `GENERALIZATION.json` and `GENERALIZATION.md`, that are not in this package.
  Their SHA-256 values are in `AUDIT.md`. Without them the script stops at the
  first of those checks. The Lean builds and nine Python checks run before that
  point; the checks listed after it in the script do not run.
- The logs in `logs/` are from the release run. They have not been reproduced on
  a second machine.
- The axiom scan in `verify.sh` reads one line at a time, so it checks only the
  first line of an axiom report that wraps. A separate scan that reads whole
  reports found 572 in `logs/`: 492 list axioms, one of them wrapped over several
  lines, and 80 list none. Every axiom named is one of `propext`,
  `Classical.choice` and `Quot.sound`.

## Prior work and overlap

Added on 24 December 2026, after the first release. The comparison is with the
public prize kit `WolframInstitute/Rule30PrizeKit` at commit
`2c7ae5e63c893a3d07cb6b8ff278b5982ff7816a` (23 December 2026). Record numbers
are the kit's own, from its `lean/README.md`. Each item below was read in the kit
at that commit. Nothing in the kit was built or run for this note.

- **A sharper counting bound is already in the kit.**
  `Rule30OneColumnCapacity.lean` (record `R30-20261204-2d9ea1`) gives the exact
  growth rate of the one-column masked eastern observation words over all centre
  words: base `((3 + sqrt 13)/2)^(1/4)`, about 1.3480927, with a matching lower
  bound from the centre word `0001` repeated. The base proved here is 88/65,
  about 1.3538462, which is larger and so weaker. The kit states that the west
  neighbour is determined by the centre column and that masked observation, so
  the two counts appear to be the same quantity. This package does not prove the
  two definitions equal. Its own log `logs/claim3_independent.txt` records
  `rho_0001` = 3.3027756..., which is `(3 + sqrt 13)/2`, the fourth power of the
  kit's base.
- **White-run traces.** `Rule30TransitionVocabulary.white_trace` in the kit
  already describes the west column along a run of white centre cells that ends
  in a black cell. The kit's open pull requests 502 and 504 (both cite record
  `R30-20261126-19e94d`) add further white-window bounds.
- **Adjacent columns.** `Rule30Jen.not_adjacent` in the kit proves that no two
  adjacent columns of the single-cell start are both eventually periodic. A
  later audit relates this to the spike pair `c = W1 = 0010000` that `AUDIT.md`
  and `SeamRealizability.lean` treat here. That link has not been rechecked for
  this note.
- **Rule 210.** `Rule30Rule210Clock.lean` in the kit cites records
  `R30-20261022-920c1b` and `R30-20261023-1bf4dc` for the period-2 clock under
  Rule 210, one-sided and two-sided.
- **Centre word `001`.** `Rule30EtherThreeLeft.lean` in the kit states the open
  statement `Q001` and reports a search, which it says is not kernel-checked,
  that every start of width at most 37 violates it by time 94. The kit's
  `Rule30ZeroBoundaryPeriodLanes`, which states the same kind of open statement
  for every word of the form `0...01` and names `Q001` as the case of period 3,
  cites record `R30-20261022-0cac94`.

One correction to how this package should be read. `ProjectedW1Prefixes` in
`lean/Claim3Wrapper.lean` is an over-count: it contains every west prefix that an
orbit produces, and it can contain more. A later audit reports that on the centre
word `0100` it holds 4 words where the exact projection holds 3. That figure has
not been rechecked for this note. The theorems are not affected: they state that
actual prefixes lie in the set and give an upper bound on its size.

If you find an error, open an issue on this repository.
