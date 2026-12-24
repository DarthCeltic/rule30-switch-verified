# Independent audit of Claim 1 (white-run seam/ratchet)

## Verdict

**Validated, with one necessary indexing caveat at `w = 1`.** The east
monotonicity law, the west ratchet law for `w >= 2`, and the advertised upper
bound `w + 1` all follow from the two seam equations alone. No hypothesis on
`E2` is needed. In fact the abstract ratchet condition has **exactly** `w + 1`
strings of length `w`, proved in Lean for every natural `w`.

This is a local per-run result. It does not by itself prove a global entropy
bound for every center sequence, and it does not solve Wolfram's Q1.

## Exact derivation

Write `c_k = c(t+k)`, `e_k = E1(t+k)`, `q_k = E2(t+k)`, and
`w_k = W1(t+k)`. Assume `c_0 = ... = c_(w-1) = 0` and `c_w = 1`.

For every `0 <= k < w`, the east seam equation reduces to

```
e_(k+1) = e_k OR q_k,
```

so `e_k <= e_(k+1)`. Transitivity gives the full chain through `e_w`.

For `0 <= k < w-1`, both `c_k` and `c_(k+1)` are zero. The center seam
equation therefore says

```
0 = w_k XOR e_k,
```

hence `w_k = e_k`. At the final white cell, `c_(w-1) = 0` and `c_w = 1`, so

```
1 = w_(w-1) XOR e_(w-1),
```

hence `w_(w-1) = NOT e_(w-1)`.

Consequently `w_0, ..., w_(w-2)` is nondecreasing. For `w >= 2`, monotonicity
`e_(w-2) <= e_(w-1)` also gives

```
w_(w-2) <= NOT w_(w-1).
```

### The `w = 1` caveat

There is no penultimate bit in the length-one word. The ratchet chain must be
read with an empty ordinary-prefix part, or the final inequality must be
stated only for `w >= 2`. The valid final relation is just
`W1(t) = NOT E1(t)`. Both west words `0` and `1` occur in the local seam
model, so the count is still `2 = w+1`.

## Exact count and candidate strings

For `w = 1`, the candidates are `0, 1`.

For `w >= 2`, a nondecreasing prefix of length `w-1` either:

1. ends in zero, hence is all zero, and the last bit is arbitrary; or
2. ends in one, and the final ratchet inequality forces the last bit to zero.

There are respectively `2` and `w-1` possibilities, hence exactly `w+1`.
Explicitly, the candidate set is

```
{ 0^w, 0^(w-1) 1 }
  union { 0^j 1^(w-1-j) 0 | 0 <= j <= w-2 }.
```

For example, the four strings for `w = 3` are `000, 001, 010, 110`.

The upper bound applies to actual Rule 30 orbits because their west words are
a subset of these candidates. Exhaustion of all candidates by actual global
two-sided orbits is **not** proved; the Python sharpness statement concerns
the local seam model with freely enumerated `E2`.

## Lean formalization

`Claim1.lean` compiles with Mathlib and contains no `sorry` or `admit`.
Important declarations are:

- `east_step`, `east_mono`: east monotonicity, including `E1(t+w)`;
- `west_eq_east`, `west_last`: the two XOR consequences;
- `west_step`, `west_boundary`: the west prefix and final ratchet inequality;
- `westWord_ratchet`, `westWord_mem_candidateSet`: the actual time-ordered
  west word belongs to the finite candidate set;
- `mem_candidateSet`: membership is exactly the ratchet property plus length;
- `candidateSet_card`: the candidate set has exactly `w + 1` elements.

Every theorem has a `#print axioms` command. The clean run reported only
`propext`, `Classical.choice`, and `Quot.sound` (and no `sorryAx`). The full
output is in `claim1_lean.log`.

Reproduce with:

```bash
lean Claim1.lean
```

## Finite cross-check

`claim1_check.py` independently enumerates, for each `w = 1..8`, every initial
east bit and every choice of `w` west bits and `w` unconstrained `E2` bits. It
simulates the scalar Rule 30 seam, retains exactly center traces `0^w 1`, and
checks all equations and candidate sets. It also enumerates the abstract
ratchet constraint for `w = 1..16`.

Result:

```text
w=1: exactly 2 = w+1 strings: 0 1
w=2: exactly 3 = w+1 strings: 00 01 10
w=3: exactly 4 = w+1 strings: 000 001 010 110
...
PASS: exhaustive seam enumeration w=1..8; constraint enumeration w=1..16
```

The full output is in `claim1_check.log`. Reproduce with:

```bash
python3 claim1_check.py
```
