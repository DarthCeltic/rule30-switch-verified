#!/usr/bin/env python3
"""Exhaustive finite audit of the Rule 30 white-run seam laws.

E2 is deliberately unconstrained.  For each w we enumerate E1(t), all w bits
of W1, and all w bits of E2, then retain exactly the runs 0^w 1 at the center.
"""
from itertools import product


def f30(l: int, c: int, r: int) -> int:
    return l ^ (c | r)


def predicted(w: int) -> set[str]:
    if w == 1:
        return {"0", "1"}
    ans = {"0" * w, "0" * (w - 1) + "1"}
    ans |= {"0" * j + "1" * (w - 1 - j) + "0" for j in range(w - 1)}
    return ans


def constraint_strings(w: int) -> set[str]:
    ans = set()
    for bits in product((0, 1), repeat=w):
        ok = all(bits[k] <= bits[k + 1] for k in range(w - 2))
        if w >= 2:
            ok &= bits[w - 2] <= 1 - bits[w - 1]
        if ok:
            ans.add("".join(map(str, bits)))
    return ans


def audit(w: int) -> set[str]:
    seen = set()
    tested = 0
    # c[0] = 0; arrays W and Q (Q=E2) each have one bit per white step.
    for values in product((0, 1), repeat=2 * w + 1):
        initial_e, flat = values[0], values[1:]
        W, Q = flat[:w], flat[w:]
        c, E = [0], [initial_e]
        for k in range(w):
            c.append(f30(W[k], c[k], E[k]))
            E.append(f30(c[k], E[k], Q[k]))
        if c[1:w] != [0] * (w - 1) or c[w] != 1:
            continue
        tested += 1
        assert all(E[k] <= E[k + 1] for k in range(w))
        assert all(W[k] == E[k] for k in range(w - 1))
        assert W[w - 1] == 1 - E[w - 1]
        assert all(W[k] <= W[k + 1] for k in range(w - 2))
        if w >= 2:
            assert W[w - 2] <= 1 - W[w - 1]
        word = "".join(map(str, W))
        assert word in constraint_strings(w)
        seen.add(word)
    assert tested > 0
    assert seen == predicted(w), (w, seen, predicted(w))
    assert constraint_strings(w) == predicted(w)
    assert len(seen) == w + 1
    return seen


def main() -> None:
    for w in range(1, 9):
        seen = audit(w)
        print(f"w={w}: exactly {len(seen)} = w+1 strings: {' '.join(sorted(seen))}")
    for w in range(1, 17):
        assert len(constraint_strings(w)) == w + 1
    print("PASS: exhaustive seam enumeration w=1..8; constraint enumeration w=1..16")


if __name__ == "__main__":
    main()
