#!/usr/bin/env python3
"""Independent scalar replay of the Lean-certified periodic Rule 30 examples."""
from search_periodic_rows import step_ring

ROWS = (996, 1086, 3651)
SHIFTED_ROWS = (1992, 2172, 3207)


def f(l: int, c: int, r: int) -> int:
    """Rule 30 directly from its eight-entry truth table."""
    return (30 >> (4 * l + 2 * c + r)) & 1


def scalar_step(row: int, width: int) -> int:
    out = 0
    for i in range(width):
        l = (row >> (i - 1)) & 1 if i else 0
        c = (row >> i) & 1
        r = (row >> (i + 1)) & 1
        out |= f(l, c, r) << i
    return out


def x(t: int, i: int) -> int:
    return (ROWS[t % 3] >> (i % 12)) & 1


def shifted_x(t: int, i: int) -> int:
    return (SHIFTED_ROWS[t % 3] >> (i % 12)) & 1


def alt_x(t: int, i: int) -> int:
    return int(i % 2 == 0)


def check_orbit(orbit) -> None:
    for t in range(-30, 31):
        for i in range(-30, 31):
            assert orbit(t + 1, i) == f(orbit(t, i - 1), orbit(t, i),
                                        orbit(t, i + 1))


def main() -> None:
    # Verify the truth table and the integer-bit update independently.
    expected = (0, 1, 1, 1, 1, 0, 0, 0)
    assert tuple(f(l, c, r) for l in (0, 1) for c in (0, 1)
                 for r in (0, 1)) == expected
    for row in range(256):
        padded = row << 8
        assert scalar_step(padded, 24) == ((padded << 1) ^ (padded | (padded >> 1)))

    assert len(set(ROWS)) == 3
    for row in ROWS:
        assert step_ring(row, 12) in ROWS
    for a, b in zip(ROWS, ROWS[1:] + ROWS[:1]):
        assert step_ring(a, 12) == b
    for row, shifted in zip(ROWS, SHIFTED_ROWS):
        # Spatial translation on the ring, including the wraparound bit.
        assert shifted == ((row << 1) & 4095) | (row >> 11)
    for a, b in zip(SHIFTED_ROWS, SHIFTED_ROWS[1:] + SHIFTED_ROWS[:1]):
        assert step_ring(a, 12) == b

    check_orbit(x)
    check_orbit(shifted_x)
    check_orbit(alt_x)

    for t in range(-60, 61):
        assert x(t, 0) == (0, 0, 1)[t % 3]
        assert shifted_x(t, 0) == (0, 0, 1)[t % 3]
        assert alt_x(t, 0) == 1
        assert alt_x(t, -1) == 0
        assert x(t + 3, 17) == x(t, 17)
        assert x(t, 17 + 12) == x(t, 17)

    west = ''.join(str(x(0, -j)) for j in range(1, 8))
    shifted_west = ''.join(str(shifted_x(0, -j)) for j in range(1, 8))
    assert west == '0011111'
    assert shifted_west == '0111110'
    assert ''.join(str(x(t, -1)) for t in range(3)) == '001'
    assert ''.join(str(shifted_x(t, -1)) for t in range(3)) == '011'

    # Cross-check the two realized self-loops against the supplied artifact.
    import json
    from pathlib import Path
    root = next(p for p in (Path(__file__).resolve().parent, *Path(__file__).resolve().parents) if (p / 'attachments/audit-and-formally-verify-ugn7/GENERALIZATION.json').exists())
    path = root / 'attachments/audit-and-formally-verify-ugn7/GENERALIZATION.json'
    artifact = json.load(open(path))['q001_s2_graph']
    edges = {(e[0], e[1]) for e in artifact['all_edges']}
    assert (west, west) in edges
    assert (shifted_west, shifted_west) in edges

    print('PASS: direct Rule 30 truth table and bit-plane update')
    print('PASS: integer two-sided local equations for t,i in [-30,30]')
    print('PASS: row cycles', ROWS, 'and', SHIFTED_ROWS)
    print('PASS: center=(001)^infinity in both spatial phases')
    print('PASS: west self-loops', west, 'and', shifted_west, 'occur in GENERALIZATION.json')
    print('PASS: alternating nonzero fixed row has center=1 and W1=0 forever')
    print('Scope: these are periodic-background examples, not the single-black-cell Q1 orbit.')

if __name__ == '__main__':
    main()
