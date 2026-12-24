#!/usr/bin/env python3
"""Finite-horizon realizability checks for the Rule 30 seam model."""
from itertools import product


def f(l: int, c: int, r: int) -> int:
    return l ^ (c | r)


# Two-sided infinite data satisfying center, E1 and E2 seams, but not
# realizable by an orbit.  These are the exact definitions in the Lean file.
def rogue_c(t: int) -> int:
    return int(1 <= t)


def rogue_w(t: int) -> int:
    return int(t < 0)


def rogue_e1(t: int) -> int:
    return int(t < 2)


def rogue_e2(t: int) -> int:
    return int(2 <= t)


def rogue_e3(t: int) -> int:
    return int(t < 1)


# Sharper forward example: even the projected (c,W1) pair has no orbit.
def gap_c(t: int) -> int:
    return int(t == 2)


def gap_e1(t: int) -> int:
    return int(t in (1, 2))


def gap_e2(t: int) -> int:
    return int(t in (0, 1))


def gap_e3(t: int) -> int:
    return int(t == 2)


def laws_1_2(tr) -> bool:
    """Check Claims 1/2 on every white run/isolated black in a finite prefix."""
    c, w, a, b = tr
    T = len(c)
    for s in range(T - 1):
        for width in range(1, T - s):
            if c[s + width] != 1 or any(c[s + k] for k in range(width)):
                continue
            if any(a[s + k] > a[s + k + 1] for k in range(width)):
                return False
            if width >= 2:
                if any(w[s + k] > w[s + k + 1] for k in range(width - 1)):
                    return False
                if w[s + width - 2] > (1 - w[s + width - 1]):
                    return False
    for q in range(1, T - 1):
        if c[q - 1] == 0 and c[q] == 1 and c[q + 1] == 0 and w[q - 1] == 0:
            if not (a[q - 1] == 1 and a[q] == 1 and a[q + 1] == 0):
                return False
            if q + 2 < T and w[q + 1] != c[q + 2]:
                return False
    return True


def abstract_trajectories(T: int):
    """Yield (c,w,e1,e2), each T bits, satisfying the two displayed seams."""
    if T < 1:
        raise ValueError("T must be positive")
    for c0, w0, a0, b0 in product((0, 1), repeat=4):
        yield from extend((c0,), (w0,), (a0,), (b0,), T)


def extend(c, w, a, b, T):
    if len(c) == T:
        yield c, w, a, b
        return
    cn = f(w[-1], c[-1], a[-1])
    an = f(c[-1], a[-1], b[-1])
    for wn, bn in product((0, 1), repeat=2):
        yield from extend(c + (cn,), w + (wn,), a + (an,), b + (bn,), T)


def east2_local_condition(tr) -> bool:
    """Necessary for some abstract E3 sequence to realize E2."""
    c, w, a, b = tr
    return all(not b[t] or b[t + 1] == (1 ^ a[t])
               for t in range(len(c) - 1))


def east_witness(tr):
    """Return initial bits E3(0)..E_{T+1}(0), or None if unrealizable."""
    c, w, a, b = tr
    T = len(c)
    if T == 1:
        return ()
    for free in product((0, 1), repeat=T - 1):
        row = [a[0], b[0], *free]  # E1(0) .. E_{T+1}(0)
        good = True
        for t in range(T - 1):
            nxt = []
            left = c[t]
            for j in range(len(row) - 1):
                nxt.append(f(left, row[j], row[j + 1]))
                left = row[j]
            if nxt[0] != a[t + 1] or nxt[1] != b[t + 1]:
                good = False
                break
            row = nxt
        if good:
            return free
    return None


def replay_witness(tr, free) -> bool:
    c, w, a, b = tr
    T = len(c)
    row = [a[0], b[0], *free]
    assert row[0] == a[0] and row[1] == b[0]
    for t in range(T - 1):
        nxt = []
        left = c[t]
        for j in range(len(row) - 1):
            nxt.append(f(left, row[j], row[j + 1]))
            left = row[j]
        assert nxt[0] == a[t + 1] and nxt[1] == b[t + 1]
        row = nxt
    return True


def main():
    # Two-sided rogue replay, including every phase convention used in Lean.
    for t in range(-40, 40):
        assert rogue_c(t + 1) == f(rogue_w(t), rogue_c(t), rogue_e1(t))
        assert rogue_e1(t + 1) == f(rogue_c(t), rogue_e1(t), rogue_e2(t))
        assert rogue_e2(t + 1) == f(rogue_e1(t), rogue_e2(t), rogue_e3(t))
    # In any actual orbit with rogue c,E1,E2, the E2 equations force these.
    # h20: 0 = 1 XOR E3(0), h21: 1 = 1 XOR E3(1).
    forced_e30 = 1
    forced_e31 = 0
    assert forced_e30 == 1 and forced_e31 == 0
    # But at (t,i)=(0,3), left=E2(0)=0 and current=E3(0)=1 force 1.
    assert f(rogue_e2(0), forced_e30, 0) == 1
    assert f(rogue_e2(0), forced_e30, 1) == 1
    assert forced_e31 != f(rogue_e2(0), forced_e30, 0)
    print("Two-sided rogue: all 240 seam instances passed; E3 contradiction verified")
    print("t:      ", list(range(-2, 5)))
    print("c:      ", [rogue_c(t) for t in range(-2, 5)])
    print("W1:     ", [rogue_w(t) for t in range(-2, 5)])
    print("E1:     ", [rogue_e1(t) for t in range(-2, 5)])
    print("E2:     ", [rogue_e2(t) for t in range(-2, 5)])
    print("E3:     ", [rogue_e3(t) for t in range(-2, 5)])

    for t in range(30):
        assert gap_c(t + 1) == f(gap_c(t), gap_c(t), gap_e1(t))
        assert gap_e1(t + 1) == f(gap_c(t), gap_e1(t), gap_e2(t))
        assert gap_e2(t + 1) == f(gap_e1(t), gap_e2(t), gap_e3(t))
    gap7 = (tuple(gap_c(t) for t in range(7)),
            tuple(gap_c(t) for t in range(7)),
            tuple(gap_e1(t) for t in range(7)),
            tuple(gap_e2(t) for t in range(7)))
    assert east2_local_condition(gap7) and laws_1_2(gap7)
    assert east_witness(gap7) is None
    projected_aux = [tr for tr in abstract_trajectories(7)
                     if tr[0] == gap7[0] and tr[1] == gap7[1]]
    assert len(projected_aux) == 16
    assert all(east_witness(tr) is None for tr in projected_aux)
    strong_aux = [tr for tr in projected_aux
                  if east2_local_condition(tr) and laws_1_2(tr)]
    assert len(strong_aux) == 3
    print("Gap c=W1=0010000: 16 projected auxiliaries, 3 strong/local, 0 realizable")

    # Exhaustively find all projected failures after the E2-local filter.
    groups = {}
    for tr in abstract_trajectories(7):
        if not east2_local_condition(tr):
            continue
        key = (tr[0], tr[1])
        g = groups.setdefault(key, [False, False])
        g[0] = g[0] or laws_1_2(tr)
        g[1] = g[1] or (east_witness(tr) is not None)
    failures = [(key, g[0]) for key, g in groups.items() if not g[1]]
    assert len(failures) == 16 and sum(law for key, law in failures) == 8
    print("T=7 E2-local projected failures:", len(failures),
          "; with a Laws-1/2 auxiliary:", sum(law for key, law in failures))

    rogue = ((0, 0), (0, 1), (0, 1), (1, 0))
    assert list(abstract_trajectories(2)).count(rogue) == 1
    assert not east2_local_condition(rogue)
    assert east_witness(rogue) is None
    print("T=2 rogue c,W1,E1,E2:", rogue)
    print("T=2 rogue satisfies both displayed seams but is unrealizable")

    for T in range(1, 7):
        total = local = real = 0
        deep_example = None
        for tr in abstract_trajectories(T):
            total += 1
            loc = east2_local_condition(tr)
            local += loc
            wit = east_witness(tr)
            if wit is not None:
                real += 1
                assert replay_witness(tr, wit)
            elif loc and deep_example is None:
                deep_example = tr
        print(f"T={T}: abstract={total}, E2-local={local}, realizable={real}")
        if deep_example is not None:
            print("  E2-local but unrealizable:", deep_example)

    for left, cur, nxt in product((0, 1), repeat=3):
        exists_right = any(nxt == f(left, cur, right) for right in (0, 1))
        assert exists_right == (not cur or nxt == (1 ^ left))
    print("8/8 one-column extension truth-table cases passed")


if __name__ == "__main__":
    main()
