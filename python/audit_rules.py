#!/usr/bin/env python3
"""Independent finite seam audit for Wolfram rules 90, 150, 210, and 30.

Semantics: the center is white for w ticks. For each tick i < w we require
c_{i+1}=terminal_black iff i=w-1 (otherwise c_{i+1}=0). E1/E2 are existentially
quantified finite east-state traces and W1 is determined by the actual rule.
No source code from the other swarm is used.
"""
from __future__ import annotations

from itertools import product
from math import log2

RULES = (90, 150, 210, 30)


def wolfram(rule: int, left: int, center: int, right: int) -> int:
    assert all(bit in (0, 1) for bit in (left, center, right))
    return (rule >> (4 * left + 2 * center + right)) & 1


def simplified(rule: int, left: int, center: int, right: int) -> int:
    if rule == 90:
        return left ^ right
    if rule == 150:
        return left ^ center ^ right
    if rule == 210:
        return left ^ ((1 - center) & right)
    if rule == 30:
        return left ^ (center | right)
    raise ValueError(rule)


def flip_last(word: tuple[int, ...]) -> tuple[int, ...]:
    if not word:
        return word
    return word[:-1] + (1 - word[-1],)


def east_step(rule: int, e: int, q: int) -> int:
    """E1' on a white-center tick; q is E2."""
    return wolfram(rule, 0, e, q)


def model_words(rule: int, w: int, terminal_black: int) -> set[tuple[int, ...]]:
    """Enumerate E1 paths and use the derived white-center W=E1 relation.

    This model is checked below against direct truth-table seam enumeration.
    """
    assert w >= 1 and terminal_black in (0, 1)
    paths = {(e,): (e,) for e in (0, 1)}
    for _ in range(1, w):
        new = {}
        for path in paths.values():
            e = path[-1]
            for enext in (0, 1):
                # Existence of some E2 giving this E1 transition.
                if any(east_step(rule, e, q) == enext for q in (0, 1)):
                    new[path + (enext,)] = path + (enext,)
        paths = new
    ans = set()
    for epath in paths.values():
        word = epath if not terminal_black else flip_last(epath)
        # Every path has a one-tick east extension, so its last E2 also exists.
        e = epath[-1]
        assert any(east_step(rule, e, q) in (0, 1) for q in (0, 1))
        ans.add(word)
    return ans


def direct_words(rule: int, w: int, terminal_black: int) -> set[tuple[int, ...]]:
    """Direct enumeration of initial E1 and all E2 bits using rule number."""
    ans = set()
    # initial E1 followed by w E2 values; E1 thereafter is determined.
    for assignment in product((0, 1), repeat=w + 1):
        e = assignment[0]
        qs = assignment[1:]
        candidate_positions = []
        possible = True
        for i in range(w):
            cnext = terminal_black if i == w - 1 else 0
            matching_w = [west for west in (0, 1)
                          if wolfram(rule, west, 0, e) == cnext]
            if len(matching_w) != 1:
                possible = False
                break
            candidate_positions.append(matching_w[0])
            e = wolfram(rule, 0, e, qs[i])
        if possible:
            ans.add(tuple(candidate_positions))
    return ans


def expected_count(rule: int, w: int) -> int:
    if rule in (90, 150):
        return 1 << w
    if rule == 30:
        return w + 1
    # fib(0)=0, fib(1)=1; no-11 words of length w number fib(w+2).
    a, b = 0, 1
    for _ in range(w + 2):
        a, b = b, a + b
    return a


def no11(word: tuple[int, ...]) -> bool:
    return all(not (a == b == 1) for a, b in zip(word, word[1:]))


def monotone01(word: tuple[int, ...]) -> bool:
    return all(a <= b for a, b in zip(word, word[1:]))


def main() -> None:
    # Independent truth-table check of every simplified local formula.
    for rule in RULES:
        for l, c, r in product((0, 1), repeat=3):
            assert wolfram(rule, l, c, r) == simplified(rule, l, c, r), (rule, l, c, r)
    print("PASS: all 32 simplified local-rule entries match Wolfram numbering")

    # The existential one-tick east transition graphs, with E2 eliminated.
    for rule in RULES:
        graph = {(e, enext) for e in (0, 1) for enext in (0, 1)
                 if any(east_step(rule, e, q) == enext for q in (0, 1))}
        print(f"rule {rule:3}: E1 transitions {sorted(graph)}")

    for terminal_black in (0, 1):
        print(f"\nterminal_black={terminal_black}")
        for w in range(1, 13):
            for rule in RULES:
                direct = direct_words(rule, w, terminal_black)
                model = model_words(rule, w, terminal_black)
                assert direct == model, (rule, w, terminal_black, direct ^ model)
                assert len(direct) == expected_count(rule, w), (rule, w, len(direct))
        print("PASS: direct/model word sets and counts agree for w=1..12, all four rules")

    # Structural assertions for interior white-to-white words.
    for w in range(1, 13):
        assert model_words(90, w, 0) == set(product((0, 1), repeat=w))
        assert model_words(150, w, 0) == set(product((0, 1), repeat=w))
        assert all(no11(word) for word in model_words(210, w, 0))
        assert all(monotone01(word) for word in model_words(30, w, 0))
    print("PASS: interior 90/150=all words, 210=no-11, 30=monotone-01")

    # Small exact sets expose the endpoint convention.
    for rule in RULES:
        print(f"rule {rule:3}, w=2, interior: {sorted(model_words(rule, 2, 0))}")
        print(f"rule {rule:3}, w=2, ending 1: {sorted(model_words(rule, 2, 1))}")
    witness = (1, 1)
    assert witness in direct_words(210, 2, 1)
    assert not no11(witness)
    assert (1, 0) not in direct_words(210, 2, 1)
    print("COUNTEREXAMPLE: Rule 210, center 001 and W1=11 is realizable; W1=10 is not")
    print("WITNESS: E1(0..2)=(1,0,0), E2(0..1)=(0,0); center seam is 0,0,1")

    # Check the witness literally, including east equations.
    c = (0, 0, 1)
    west = (1, 1)
    e = (1, 0, 0)
    q = (0, 0)
    for i in range(2):
        assert wolfram(210, west[i], c[i], e[i]) == c[i + 1]
        assert wolfram(210, c[i], e[i], q[i]) == e[i + 1]
    print("PASS: literal truth-table replay of the 001/W1=11 witness")

    print("\nAsymptotic seam-word growth per white tick:")
    print(f"90/150: {log2(2):.12f} bit/tick")
    print("30:     0 bit/tick (polynomial w+1)")
    print(f"210:    log2(phi) = {log2((1 + 5 ** 0.5) / 2):.12f} bit/tick")
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
