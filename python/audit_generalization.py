#!/usr/bin/env python3
"""Independent exact-Boolean cross-check of GENERALIZATION.json.

The cone enumerator uses numpy boolean arrays, not the source's integer
bitplanes. Bit j of a west mask is W_{j+1}; bit j of an east mask is
E_{j+1}. Assignment = west_mask | (east_mask << radius).
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path

import numpy as np

def find_repo_root(start: Path) -> Path:
    for p in (start, *start.parents):
        if (p / "attachments/audit-and-formally-verify-ugn7/GENERALIZATION.json").exists():
            return p
    raise FileNotFoundError("project root containing attachments")

ROOT = find_repo_root(Path(__file__).resolve().parent)
SOURCE = ROOT / "attachments/audit-and-formally-verify-ugn7/GENERALIZATION.json"
DEFAULT_OUTPUT = ROOT / "results/generalization_crosscheck.json"


def bits(values) -> str:
    return "".join(str(int(v)) for v in values)


def mask_bits(mask: int, width: int) -> str:
    return "".join(str((mask >> j) & 1) for j in range(width))


def enumerate_cones(radius: int, trace: str, state_width: int,
                    record_time: int | None = None):
    """Enumerate initial radius-`radius` west/east cones with fixed c(0)=0.

    Returns surviving assignment ids, initial west states, optional west
    states at `record_time`, and (when record_time=3) temporal W1 words at
    t=0,1,2,3. Every center bit in `trace` is checked.
    """
    assert trace[0] == "0"
    count = 1 << (2 * radius)
    ids = np.arange(count, dtype=np.uint32)
    row = np.zeros((count, 2 * radius + 1), dtype=np.bool_)
    for j in range(radius):
        row[:, radius - 1 - j] = ((ids >> j) & 1).astype(np.bool_)
        row[:, radius + 1 + j] = ((ids >> (radius + j)) & 1).astype(np.bool_)

    later = None
    patterns = None
    if record_time == 3:
        patterns = np.zeros((count, 4), dtype=np.uint8)
        patterns[:, 0] = row[:, radius - 1]

    for t in range(len(trace) - 1):
        # F(l,c,r) = l XOR (c OR r), applied to all assignments at once.
        row = np.logical_xor(row[:, :-2],
                             np.logical_or(row[:, 1:-1], row[:, 2:]))
        good = row[:, row.shape[1] // 2] == (trace[t + 1] == "1")
        ids = ids[good]
        row = row[good]
        if later is not None:
            later = later[good]
        if patterns is not None:
            patterns = patterns[good]
            if t + 1 < 4:
                patterns[:, t + 1] = row[:, row.shape[1] // 2 - 1]
        if record_time is not None and t + 1 == record_time:
            mid = row.shape[1] // 2
            later = np.zeros((len(ids), state_width), dtype=np.uint8)
            for j in range(state_width):
                later[:, j] = row[:, mid - 1 - j]

    initial = np.zeros((len(ids), state_width), dtype=np.uint8)
    for j in range(state_width):
        initial[:, j] = ((ids >> j) & 1).astype(np.uint8)
    return ids, initial, later, patterns


def strongly_connected_components(vertices, edges):
    """Tarjan SCC, with sorted output for stable comparisons."""
    adj = {v: [] for v in vertices}
    for a, b in edges:
        adj[a].append(b)
    index = 0
    stack, on_stack = [], set()
    indices, low = {}, {}
    result = []

    def visit(v):
        nonlocal index
        indices[v] = low[v] = index
        index += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj[v]:
            if w not in indices:
                visit(w)
                low[v] = min(low[v], low[w])
            elif w in on_stack:
                low[v] = min(low[v], indices[w])
        if low[v] == indices[v]:
            component = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                component.append(w)
                if w == v:
                    break
            result.append(sorted(component))

    for v in sorted(vertices):
        if v not in indices:
            visit(v)
    return sorted(result, key=lambda c: (c[0], len(c)))


def state_table(source, radius, trace, width):
    ids, initial, _, _ = enumerate_cones(radius, trace, width)
    states = sorted({bits(row) for row in initial})
    return ids, states


def graph_table(source, key, radius, trace, width):
    ids, initial, later, patterns = enumerate_cones(
        radius, trace, width, record_time=3)
    pairs = [(bits(a), bits(b)) for a, b in zip(initial, later)]
    counts = Counter(pairs)
    by_assignment = {
        int(assignment): (pair, bits(patterns[i]))
        for i, (assignment, pair) in enumerate(zip(ids, pairs))
    }
    graph = source[key]
    source_edges = {(a, b) for a, b, _ in graph["all_edges"]}
    assert set(counts) == source_edges, (set(counts) - source_edges,
                                         source_edges - set(counts))
    # Every source witness assignment is independently replayed and matched.
    for a, b, assignment in graph["all_edges"]:
        assert by_assignment[assignment][0] == (a, b), (a, b, assignment)

    vertices = set(graph["s2_states"] if key == "q001_s2_graph"
                   else source["cross_check"]["s1_states"])
    sccs = strongly_connected_components(vertices, source_edges)
    cyclic = sorted((c for c in sccs
                     if len(c) > 1 or (c[0], c[0]) in source_edges),
                    key=lambda c: c[0])
    expected_cyclic = sorted((sorted(c) for c in
                              graph["graph_summary" if key == "q001_s2_graph"
                                    else "summary"]["cyclic_sccs"]),
                             key=lambda c: c[0])
    assert cyclic == expected_cyclic

    pattern_map = defaultdict(set)
    if patterns is not None:
        for pair, pattern in zip(pairs, patterns):
            pattern_map[pair].add(bits(pattern))
    return {
        "valid_paired_cones": len(ids),
        "edge_count": len(counts),
        "edge_witness_counts": {f"{a}->{b}": counts[(a, b)]
                                for a, b in sorted(counts)},
        "all_source_edge_witnesses_replayed": True,
        "sccs": sccs,
        "cyclic_sccs": cyclic,
        "temporal_W1_patterns_by_edge": {
            f"{a}->{b}": sorted(pattern_map[(a, b)])
            for a, b in sorted(pattern_map)
        },
    }


def word_tables(source):
    output = {}
    for word_result in source["word_results"]:
        word = word_result["word"]
        radius = len(word)
        trace = word_result["one_block_center_trace"]
        ids, initial, _, _ = enumerate_cones(radius, trace, radius)
        states = sorted({bits(row) for row in initial})
        assert states == sorted(word_result["projection_states"])
        assert states == sorted(word_result["black_phase_states"])
        extensions = defaultdict(set)
        for assignment, west in zip(ids, initial):
            east = (int(assignment) >> radius) & ((1 << radius) - 1)
            extensions[bits(west)].add(mask_bits(east, radius))
        expected = {k: set(v) for k, v in word_result["east_extensions"].items()}
        assert {k: set(v) for k, v in extensions.items()} == expected
        output[word] = {
            "valid_paired_cones": len(ids),
            "states": states,
            "east_extensions": {k: sorted(v) for k, v in sorted(extensions.items())},
            "matches_projection_and_black_phase": True,
        }
    return output


def internal_mask_checks(source):
    checks = 0
    for row in source["q001_extremal_triangles"]["widths_16_to_24"]:
        width = row["width"]
        assert len(row["survivors"]) == len(row["survivor_strings_W1_outward"])
        for mask, text in zip(row["survivors"], row["survivor_strings_W1_outward"]):
            assert mask_bits(mask, width) == text
            assert (mask >> (width - 1)) & 1 == 1
            checks += 1
    triangles = source["q001_extremal_triangles"]["width24_full_triangles_through_failure_start"]
    for row in source["q001_extremal_triangles"]["widths_16_to_24"]:
        if row["width"] != 24:
            continue
        mask = str(row["highest_mask"])
        trajectory = row["highest_mask_prefix_trajectory"]
        by_time = {entry["t"]: entry["W1_outward"] for entry in triangles[mask]}
        for entry in trajectory:
            t = 3 * entry["block"]
            assert by_time[t][:7] == entry["prefix"]
            checks += 1
    return checks


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    args = parser.parse_args()
    source = json.loads(SOURCE.read_text())

    s1_ids, s1_states = state_table(source, 4, "00100", 4)
    assert set(s1_states) == set(source["cross_check"]["s1_states"])
    s2_ids, s2_states = state_table(source, 7, "00100100", 7)
    assert set(s2_states) == set(source["q001_s2_graph"]["s2_states"])

    s1_graph = graph_table(source, "q001_s1_two_window_graph", 7,
                           "00100100", 4)
    assert s1_graph["valid_paired_cones"] == \
        source["q001_s1_two_window_graph"]["valid_paired_cones"]
    s2_graph = graph_table(source, "q001_s2_graph", 10,
                           "00100100100", 7)
    assert s2_graph["valid_paired_cones"] == \
        source["q001_s2_graph"]["valid_paired_cones"]

    # On the two SCC2 edges, the local temporal W1 labels are unique.
    p = s2_graph["temporal_W1_patterns_by_edge"]
    assert p["0110011->1101001"] == ["0111"]
    assert p["1101001->0110011"] == ["1010"]
    assert ("0111"[:3] + "1010") == "0111010"

    # At a block start t=3m, the center phase is 0. At t+2 the center is
    # black and its successor is white, so the center seam gives W1(t+2)=1.
    # Thus the prompt's proposed sink detector reduces to W1(3m)=0.
    # SCC2 state 0110011 also has first (W1) bit zero, so raw S2 membership
    # does not make that condition an iff. This is a projected-graph caveat,
    # not a constructed infinite full-space counterexample.
    sink = {"0011000", "0011111", "0111001", "0111110"}
    detector_states = {s for s in s2_states if s[0] == "0"}
    assert detector_states == sink | {"0110011"}

    output = {
        "rule": "F(l,c,r)=l XOR (c OR r); independent numpy Boolean replay",
        "s1_states": {"valid_cones": len(s1_ids), "states": s1_states},
        "s2_states": {"valid_cones": len(s2_ids), "states": s2_states},
        "s1_graph": s1_graph,
        "s2_graph": s2_graph,
        "scc2_temporal_W1": {
            "0110011->1101001": "0111",
            "1101001->0110011": "1010",
            "concatenated_period": "011101",
        },
        "sink_detector_caveat": {
            "states_with_W1_at_block_start_zero": sorted(detector_states),
            "extra_state_outside_SCC1": "0110011",
            "note": "W1(3m+2)=1 is phase-forced; raw membership is not iff. No infinite-orbit counterexample is claimed."
        },
        "word_projection_tables": word_tables(source),
        "internal_mask_and_prefix_checks_passed": internal_mask_checks(source),
        "not_recomputed": [
            "R=1..24 survivor width sweeps",
            "R68 result-digest provenance",
            "existence of an infinite global orbit realizing any projected SCC cycle"
        ],
    }
    args.output.write_text(json.dumps(output, indent=2, sort_keys=True) + "\n")
    print(json.dumps({
        "s1": output["s1_states"],
        "s2": output["s2_states"],
        "s1_graph": {k: s1_graph[k] for k in
                     ("valid_paired_cones", "edge_count", "cyclic_sccs")},
        "s2_graph": {k: s2_graph[k] for k in
                     ("valid_paired_cones", "edge_count", "cyclic_sccs")},
        "SCC2_period": "011101",
        "sink_detector_extra_state": "0110011",
        "word_tables": "matched",
        "internal_checks": output["internal_mask_and_prefix_checks_passed"],
        "output": str(args.output),
    }, indent=2))


if __name__ == "__main__":
    main()
