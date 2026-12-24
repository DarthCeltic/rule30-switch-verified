#!/usr/bin/env python3
"""Exact finite checks for the prefix-growth/survivor logical gap.

These are symbolic-dynamics examples, not Rule 30 simulations and not a Q1
solution.  All integer counts and rational bounds use exact arithmetic.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
def find_repo_root(start: Path) -> Path:
    for p in (start, *start.parents):
        if (p / "attachments/audit-and-formally-verify-ugn7/GENERALIZATION.json").exists():
            return p
    raise FileNotFoundError("project root containing attachments")

SOURCE = find_repo_root(HERE) / "attachments" / "audit-and-formally-verify-ugn7"
A = Fraction(339, 250)


def words(n: int) -> list[tuple[int, ...]]:
    return list(itertools.product((0, 1), repeat=n))


def one_particle_words(n: int) -> list[tuple[int, ...]]:
    return [u for u in words(n) if sum(u) <= 1]


def expected_one_particle_words(n: int) -> list[tuple[int, ...]]:
    answer = [(0,) * n]
    for k in range(n):
        u = [0] * n
        u[k] = 1
        answer.append(tuple(u))
    return answer


def extend_one_particle(u: tuple[int, ...], radius: int = 8) -> dict[int, int]:
    """Extend a projected word to a two-sided sequence with at most one 1."""
    assert sum(u) <= 1
    support = [k for k, bit in enumerate(u) if bit]
    black = support[0] if support else None
    return {k: int(k == black) for k in range(-radius, len(u) + radius)}


def shifted(w: dict[int, int], s: int) -> dict[int, int]:
    # Coordinates in this finite window are only used where both are defined.
    return {k: w[k + s] for k in w if k + s in w}


def exact_checks(max_n: int = 12) -> dict:
    rows = []
    for n in range(max_n + 1):
        got = one_particle_words(n)
        expected = expected_one_particle_words(n)
        assert len(got) == n + 1
        assert sorted(got) == sorted(expected)
        for u in got:
            w = extend_one_particle(u)
            assert sum(w.values()) <= 1
            assert tuple(w[k] for k in range(n)) == u
            for s in (-5, -1, 0, 2, 7):
                sw = shifted(w, s)
                assert sum(sw.values()) <= 1
        rows.append({
            "n": n,
            "all_binary_words": 2**n,
            "one_particle_prefixes": len(got),
            "fiberwise_independent_center_joint_prefixes": 2**n * (n + 1),
            "fixed_pair_joint_prefixes": 1,
        })
    return {"max_n": max_n, "all_exact": True, "rows": rows}


def claimed_scale_checks(max_n: int = 200) -> dict:
    # Both examples satisfy the same exponential upper-bound shape with C=2.
    # In particular n+1 <= 2*A**n for every tested n; the markdown report
    # proves the universal inequality by the decreasing tail ratio.
    worst = None
    for n in range(max_n + 1):
        ratio = Fraction(n + 1, 1) / (A**n)
        assert Fraction(n + 1, 1) <= 2 * A**n
        if worst is None or ratio > worst[1]:
            worst = (n, ratio)
    assert worst is not None
    return {
        "max_n": max_n,
        "base": str(A),
        "all_n_plus_one_at_most_2_base_pow_n": True,
        "maximum_tested_ratio_n": worst[0],
        "maximum_tested_ratio": str(worst[1]),
        "maximum_tested_ratio_float": float(worst[1]),
    }


def entropy_and_mass_rows() -> list[dict]:
    rows = []
    for n in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        mass = Fraction(n + 1, 2**n)
        rows.append({
            "n": n,
            "one_particle_prefixes": n + 1,
            "prefix_entropy_bits_per_coordinate": math.log2(n + 1) / n,
            "fair_projection_mass_exact": str(mass),
            "fair_projection_mass_float": float(mass),
            "singleton_fair_projection_mass_float": 2.0**(-n),
        })
    return rows


def source_digests() -> dict:
    result = {}
    for name in ("GENERALIZATION.json", "GENERALIZATION.md"):
        p = SOURCE / name
        if p.exists():
            result[name] = hashlib.sha256(p.read_bytes()).hexdigest()
    return result


def main() -> None:
    exact = exact_checks()
    scale = claimed_scale_checks()
    rows = entropy_and_mass_rows()
    result = {
        "scope": "abstract symbolic-dynamics counterexamples to a logical inference; no Rule 30/Q1 claim",
        "exact_enumeration": exact,
        "claimed_scale": scale,
        "entropy_and_fair_mass": rows,
        "source_sha256": source_digests(),
    }
    out = HERE / "entropy_gap_results.json"
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("PASS: exact prefix enumeration, extensions, shifts, and rational scale checks")
    print(f"one-particle prefix count: n+1 (checked n=0..{exact['max_n']})")
    print(f"fiber-independent center joint count: 2^n*(n+1), not O(({A})^n)")
    print("fixed-pair joint count: 1, with an infinite survivor")
    print(f"n+1 <= 2*({A})^n checked exactly through n={scale['max_n']}")
    print("n  log2(n+1)/n       fair mass (n+1)/2^n")
    for row in rows:
        print(f"{row['n']:3d}  {row['prefix_entropy_bits_per_coordinate']:.12f}  "
              f"{row['fair_projection_mass_float']:.6e}")
    print(f"wrote {out.name}")


if __name__ == "__main__":
    main()
