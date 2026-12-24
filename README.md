# Rule 30 switch-mechanism audit package

Lean 4 proofs and finite checks about the centre column of the Rule 30 cellular
automaton and its two neighbouring columns.

**This package does not solve Wolfram's Rule 30 Problem 1.** The audit says so in
its own bottom line, and so does every report in `reports/`. Read `AUDIT.md` first.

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
- No statement here is claimed to be new. No literature search is part of this
  package.

## Checking it

Check the files:

    sha256sum -c SHA256SUMS

Rebuild the proofs: `verify.sh` needs `lean` with Mathlib on `LEAN_PATH`.
`reports/Portability.md` gives the Lean and Mathlib versions the release run used.
No toolchain file is included.

Known limits of `verify.sh` as shipped:

- Four Python checks (`audit_generalization.py`, `audit_artifacts.py`,
  `verify_periodic.py`, `entropy_gap_checks.py`) read two input files,
  `GENERALIZATION.json` and `GENERALIZATION.md`, that are not in this package.
  Their SHA-256 values are in `AUDIT.md`. Without them the script stops at the
  first of those checks. The Lean builds and nine Python checks run before that
  point; the checks listed after it in the script do not run.
- The logs in `logs/` are from the release run. They have not been reproduced on
  a second machine.

If you find an error, open an issue on this repository.
