#!/usr/bin/env python3
"""Scalar, independent checks of the small S1/S2 projection protocols."""
from collections import Counter, defaultdict
from itertools import product


def f(l, c, r):
    return l ^ (c | r)


def replay(wm, em, radius, trace):
    """Mask bit j is at west/east distance j+1; initial center is zero."""
    row = {0: 0}
    for j in range(radius):
        row[-j-1] = (wm >> j) & 1
        row[j+1] = (em >> j) & 1
    west_states = []
    w1 = []
    for t, wanted in enumerate(trace):
        if row[0] != int(wanted):
            return None
        available_width = min(7, radius - t)
        west_states.append("".join(str(row[-j])
                                   for j in range(1, available_width + 1)))
        if radius - t >= 1:
            w1.append(row[-1])
        if t + 1 < len(trace):
            row = {p: f(row[p-1], row[p], row[p+1])
                   for p in range(-radius+t+1, radius-t)}
    return west_states, "".join(map(str, w1))


def enumerate_cones(radius, trace):
    out = []
    for wm in range(1 << radius):
        for em in range(1 << radius):
            got = replay(wm, em, radius, trace)
            if got is not None:
                out.append((wm, em, *got))
    return out


def main():
    # Exact one-block S1: radius 4, four west bits, center 00100.
    s1_cones = enumerate_cones(4, "00100")
    s1 = sorted({states[0][:4] for _, _, states, _ in s1_cones})
    print("S1 one-block:", len(s1_cones), "valid cones; states", s1)
    assert s1 == ["0011", "0110", "0111", "1101"]

    # Exact two-window S1: radius 7, state at t=0 and t=3.
    cones7 = enumerate_cones(7, "00100100")
    s1_edges = Counter((states[0][:4], states[3][:4])
                       for _, _, states, _ in cones7)
    print("S1 two-window:", len(cones7), "valid cones;", len(s1_edges), "edges")
    for edge, count in sorted(s1_edges.items()):
        print(" ", *edge, "count=", count)
    assert len(cones7) == 128
    assert set(s1_edges) == {
        ("0110", "1101"), ("1101", "0110"), ("1101", "0011"),
        ("1101", "0111"), ("0011", "0011"), ("0011", "0111"),
        ("0111", "0011"), ("0111", "0111")}

    # S2 state set itself needs only two blocks (t=0..7), not radius 10.
    s2 = sorted({states[0] for _, _, states, _ in cones7})
    print("S2 two-block states:", s2)
    assert s2 == ["0011000", "0011111", "0110011", "0111001",
                  "0111110", "1101000", "1101001", "1101111"]

    # The seven west bits determine W1(t), t=0..3, given center 001.
    # This is why the full S2 edge enumeration has one W1 trace per source.
    traces = defaultdict(set)
    for _, _, states, w1 in cones7:
        traces[states[0]].add(w1[:4])
    print("W1 traces from two-block cones:")
    for state in s2:
        print(" ", state, sorted(traces[state]))
        assert len(traces[state]) == 1

    # Explicit phase/membership counterexample cone.
    got = replay(230, 112, 10, "00100100100")
    assert got is not None
    states, w1 = got
    print("cone wm=230 em=112: from", states[0], "to", states[3],
          "center=00100100100 W1=" + w1)
    assert states[0] == "0110011" and states[3] == "1101001"
    assert w1[:4] == "0111"


if __name__ == "__main__":
    main()
