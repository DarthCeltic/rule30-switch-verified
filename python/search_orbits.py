#!/usr/bin/env python3
"""Exact forward Rule 30 searches on finite-support one-dimensional rows.

With enough zero padding, an integer bit i stores one fixed coordinate.
The global update is row' = (row << 1) XOR (row OR (row >> 1)).
No finite candidate found here is, by itself, a proof of eventual periodicity.
"""
from __future__ import annotations
from collections import defaultdict


def step(row: int) -> int:
    return (row << 1) ^ (row | (row >> 1))


def orbit(seed: int, offset: int, ticks: int):
    # Pad on the left so cells at negative coordinates are not truncated.
    # Bit base is coordinate zero for every time, not a moving window index.
    base = ticks + offset
    row = seed << base
    center = []
    rows = [row]
    for t in range(ticks):
        center.append((row >> base) & 1)
        row = step(row)
        rows.append(row)
    return center, rows


def bits(seed: int, offset: int) -> str:
    return ''.join(str((seed >> i) & 1)
                   for i in range(offset, -1, -1))


def eventual_period_candidate(a, min_tail=80, max_period=24):
    """Return (start,period) if the whole observed suffix has that period."""
    n = len(a)
    for p in range(1, max_period + 1):
        mismatches = [t for t in range(p, n) if a[t] != a[t-p]]
        start = 0 if not mismatches else mismatches[-1] - p + 1
        start = max(0, start)
        if n - start >= min_tail:
            return start, p
    return None


def main():
    R = 5
    T = 240
    found = defaultdict(list)
    for offset in range(R + 1):
        for seed in range(1 << (2 * offset + 1)):
            c, _ = orbit(seed, offset, T)
            q = eventual_period_candidate(c)
            if q is not None:
                found[q].append((offset, seed, ''.join(map(str, c[:40]))))
    for q, examples in sorted(found.items()):
        print('candidate start,period =', q, 'count =', len(examples))
        for offset, seed, prefix in examples[:16]:
            print(f'  offset={offset} seed={seed} row={bits(seed,offset)} center={prefix}')

if __name__ == '__main__':
    main()
