#!/usr/bin/env python3
"""Exact Rule 30 dynamics on finite rings, used to certify periodic rows."""
from collections import defaultdict
from search_orbits import eventual_period_candidate


def step_ring(row: int, p: int) -> int:
    mask = (1 << p) - 1
    left = ((row << 1) & mask) | (row >> (p - 1))
    right = (row >> 1) | ((row & 1) << (p - 1))
    return left ^ (row | right)


def scalar_ring(row: int, p: int) -> int:
    out = 0
    for i in range(p):
        l = (row >> ((i - 1) % p)) & 1
        c = (row >> i) & 1
        r = (row >> ((i + 1) % p)) & 1
        out |= (l ^ (c | r)) << i
    return out


def trajectory(seed: int, p: int):
    seen = {}
    rows = []
    row = seed
    while row not in seen:
        seen[row] = len(rows)
        rows.append(row)
        row = step_ring(row, p)
    return rows, seen[row]


def fundamental_period(a):
    n = len(a)
    for p in range(1, n + 1):
        if n % p == 0 and all(a[i] == a[i % p] for i in range(n)):
            return p
    raise AssertionError


def main():
    for p in range(1, 13):
        assert all(step_ring(s, p) == scalar_ring(s, p)
                   for s in range(1 << p))
        cycles = {}
        for seed in range(1 << p):
            rows, start = trajectory(seed, p)
            cyc = tuple(rows[start:])
            if seed in cyc and cyc[0] == seed:
                center = tuple((r >> 0) & 1 for r in cyc)
                cp = fundamental_period(center)
                key = (len(cyc), cp, center[:cp])
                cycles.setdefault(key, cyc)
        print(f'ring {p}: {len(cycles)} row/center cycle types')
        for (rp, cp, word), cyc in sorted(cycles.items()):
            if rp <= 12:
                print(f'  row_period={rp} center_period={cp} center={"".join(map(str,word))} rows={[bin(x) for x in cyc]}')

if __name__ == '__main__':
    main()
