#!/usr/bin/env python3
"""Complete finite-cone cross-check for the seam comparison.

For a run of w center updates, enumerate every initial row on [-w,w].  This is
exactly the light cone needed for center times 0..w and W1 times 0..w-1.
Consequently these checks include all east/west neighbor equations, not merely
existential E1/E2 traces.
"""
from itertools import product

from audit_rules import RULES, direct_words, flip_last, wolfram


def full_cone_words(rule: int, w: int, terminal_black: int) -> set[tuple[int, ...]]:
    target = (0,) * w + (terminal_black,)
    ans = set()
    width = 2 * w + 1
    for mask in range(1 << width):
        row = tuple((mask >> i) & 1 for i in range(width))
        left = -w
        center_trace = []
        west_word = []
        for _t in range(w):
            center_trace.append(row[-left])
            west_word.append(row[-left - 1])
            row = tuple(wolfram(rule, row[i - 1], row[i], row[i + 1])
                        for i in range(1, len(row) - 1))
            left += 1
        center_trace.append(row[-left])
        if tuple(center_trace) == target:
            ans.add(tuple(west_word))
    return ans


def parity_words(w: int) -> set[tuple[int, ...]]:
    """Words whose 1 bits all occur at indices of one parity."""
    return {word for word in product((0, 1), repeat=w)
            if len({i % 2 for i, bit in enumerate(word) if bit}) <= 1}


def main() -> None:
    for terminal_black in (0, 1):
        print(f"terminal_black={terminal_black}")
        for w in range(1, 9):
            seam = {rule: direct_words(rule, w, terminal_black) for rule in RULES}
            full = {rule: full_cone_words(rule, w, terminal_black) for rule in RULES}
            for rule in (90, 150, 30):
                assert full[rule] == seam[rule], (rule, w, terminal_black)
            parity = parity_words(w)
            expected210 = {flip_last(word) for word in parity} if terminal_black else parity
            assert full[210] == expected210, (w, terminal_black,
                                                sorted(full[210] ^ expected210))
            parity_count = 2 ** ((w + 1) // 2) + 2 ** (w // 2) - 1
            assert len(full[210]) == parity_count
            assert full[210] < seam[210] if w >= 4 else full[210] == seam[210]
            print(f"  w={w}: full 90/150/30=seam; "
                  f"Rule210 full={len(full[210])}, Fibonacci-seam={len(seam[210])}, "
                  f"parity formula={parity_count}")

    # The shortest deeper obstruction, independently checked in Lean as well.
    assert (1, 0, 0, 1) in direct_words(210, 4, 0)
    assert (1, 0, 0, 1) not in full_cone_words(210, 4, 0)
    print("PASS: Rule210 interior w=4 excludes seam-only W1=1001 in all 512 full cones")
    print("PASS: Rule210 full sets equal the exact parity-family formula for w=1..8")
    print("PASS: Rules 90, 150, 30 full sets equal their seam sets for w=1..8")
    print("ALL COMPLETE-CONE CHECKS PASSED")


if __name__ == "__main__":
    main()
