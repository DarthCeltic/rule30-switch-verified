#!/usr/bin/env python3
"""
Exact finite checks for the d6 direction: genuine spatially bi-infinite Rule 30
configurations, temporally periodic configurations, and lifting of periodic
center / W1 words.

Coordinates: bit i of a ring state is x(t,i), so bit 0 is c(t) and bit p-1 is
W1(t).  Local rule: F(l,c,r) = l XOR (c OR r).

Two independent finite computations are performed:
  (A) Ring cycles for spatial periods p=1..20, by exact functional-graph cycle
      enumeration.
  (B) Temporal de Bruijn SFT for temporal periods T=1..10.  Vertices are pairs
      (s_{n-1}, s_n) of T-bit temporal columns; edges enforce the local rule at
      every time phase.  Kosaraju SCCs, simple-cycle checks, and reachability
      between cyclic SCCs classify all bi-infinite walks.
No floating-point arithmetic, solver, or unverified library is used.
"""
from __future__ import annotations
import hashlib
import json
from collections import Counter
from typing import Dict, List, Tuple

# ---------- Rule 30 primitives ----------

def F(l: int, c: int, r: int) -> int:
    return l ^ (c | r)

def ring_step(x: int, p: int) -> int:
    """x bit i is site i; update all sites synchronously on Z/pZ."""
    mask = (1 << p) - 1
    rotl = ((x << 1) | (x >> (p - 1))) & mask  # bit i = x_{i-1}
    rotr = (x >> 1) | ((x & 1) << (p - 1))     # bit i = x_{i+1}
    return (rotl ^ (x | rotr)) & mask

def ring_cycles(p: int) -> List[List[int]]:
    """All periodic orbits of the Rule-30 map on p-bit rings."""
    n = 1 << p
    done = bytearray(n)
    out: List[List[int]] = []
    for s in range(n):
        if done[s]:
            continue
        path: List[int] = []
        pos: Dict[int, int] = {}
        u = s
        while not done[u] and u not in pos:
            pos[u] = len(path)
            path.append(u)
            u = ring_step(u, p)
        if u in pos:
            out.append(path[pos[u]:])
        for v in path:
            done[v] = 1
    return out

def bit(x: int, i: int) -> int:
    return (x >> i) & 1

def ring_string(x: int, p: int) -> str:
    return ''.join(str(bit(x, i)) for i in range(p))

# ---------- Temporal de Bruijn SFT ----------

def successors(a: int, b: int, T: int) -> Tuple[int, ...]:
    """
    Vertices are pairs (a,b) of T-bit columns at consecutive spatial sites.
    An edge to (b,c) exists iff for every t mod T,
        b[t+1] = F(a[t], b[t], c[t]).
    For b[t]=1, F is independent of c[t] and forces b[t+1] = 1-a[t].
    For b[t]=0, c[t] is forced to a[t] XOR b[t+1].
    Thus all successors are obtained by filling the remaining free bits of c
    where b[t]=1.
    """
    c0 = 0
    for t in range(T):
        at = (a >> t) & 1
        bt = (b >> t) & 1
        bnext = (b >> ((t + 1) % T)) & 1
        if bt:
            if bnext != (at ^ 1):
                return ()
        else:
            if at ^ bnext:
                c0 |= 1 << t
    # c equals c0 on zero positions of b, arbitrary on one positions of b.
    res = []
    sub = b
    while True:
        res.append(c0 | sub)
        if sub == 0:
            break
        sub = (sub - 1) & b
    return tuple(res)

def kosaraju(n: int, outs: List[Tuple[int, ...]], ins: List[List[int]]) -> List[List[int]]:
    visited = bytearray(n)
    order: List[int] = []
    for s in range(n):
        if visited[s]:
            continue
        stack = [(s, 0)]
        visited[s] = 1
        while stack:
            v, i = stack[-1]
            if i < len(outs[v]):
                w = outs[v][i]
                stack[-1] = (v, i + 1)
                if not visited[w]:
                    visited[w] = 1
                    stack.append((w, 0))
            else:
                order.append(v)
                stack.pop()
    compid = [-1] * n
    comps: List[List[int]] = []
    for s in reversed(order):
        if compid[s] != -1:
            continue
        cid = len(comps)
        comp: List[int] = []
        stack = [s]
        compid[s] = cid
        while stack:
            v = stack.pop()
            comp.append(v)
            for w in ins[v]:
                if compid[w] == -1:
                    compid[w] = cid
                    stack.append(w)
        comps.append(comp)
    return comps

def temporal_sft(T: int) -> dict:
    N = 1 << T
    n = N * N
    outs: List[Tuple[int, ...]] = [()] * n
    ins: List[List[int]] = [[] for _ in range(n)]
    edge_count = 0
    for a in range(N):
        off = a * N
        for b in range(N):
            cs = successors(a, b, T)
            v = off + b
            ws = tuple(b * N + c for c in cs)
            outs[v] = ws
            edge_count += len(ws)
            for w in ws:
                ins[w].append(v)
    comps = kosaraju(n, outs, ins)
    compid = [-1] * n
    for ci, comp in enumerate(comps):
        for v in comp:
            compid[v] = ci
    cyclic: List[Tuple[int, int, int, List[int]]] = []
    for ci, comp in enumerate(comps):
        S = set(comp)
        internal = [(v, w) for v in comp for w in outs[v] if w in S]
        if len(comp) > 1 or (len(comp) == 1 and comp[0] in outs[comp[0]]):
            cyclic.append((ci, len(comp), len(internal), comp))

    # Reachability between distinct cyclic SCCs in condensation DAG.
    cadj: List[set] = [set() for _ in comps]
    for v in range(n):
        cv = compid[v]
        for w in outs[v]:
            cw = compid[w]
            if cv != cw:
                cadj[cv].add(cw)
    def reach(start: int) -> set:
        seen = {start}
        stack = [start]
        while stack:
            x = stack.pop()
            for y in cadj[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return seen
    cyc_ids = [ci for ci, _, _, _ in cyclic]
    paths_between_cycles = 0
    for ci in cyc_ids:
        r = reach(ci)
        paths_between_cycles += sum(1 for cj in cyc_ids if cj != ci and cj in r)

    cycles_info = []
    for ci, sz, internal_edges, comp in cyclic:
        S = set(comp)
        internal = {v: [w for w in outs[v] if w in S] for v in comp}
        simple = all(len(internal[v]) == 1 for v in comp) and internal_edges == sz
        order: List[int] = []
        if simple:
            start = comp[0]
            cur = start
            seen = set()
            while cur not in seen:
                seen.add(cur)
                order.append(cur)
                cur = internal[cur][0]
            simple = (cur == start and len(order) == sz)
        info = {
            "scc_vertices": sz,
            "internal_edges": internal_edges,
            "simple_directed_cycle": simple,
        }
        if simple:
            # Vertex v=(a,b); stepping takes (a,b)->(b,c), so the second
            # components along the walk are the spatial column sequence.
            syms = [v % N for v in order]
            L = len(syms)
            # Verify adjacency and local rule independently for every t.
            ok_adj = all(order[(i + 1) % L] // N == syms[i] for i in range(L))
            ok_rule = True
            for i in range(L):
                left = syms[(i - 1) % L]
                center = syms[i]
                right = syms[(i + 1) % L]
                for t in range(T):
                    bn = (center >> ((t + 1) % T)) & 1
                    if bn != F((left >> t) & 1, (center >> t) & 1, (right >> t) & 1):
                        ok_rule = False
            minsp = L
            for d in range(1, L + 1):
                if L % d == 0 and all(syms[i] == syms[i % d] for i in range(L)):
                    minsp = d
                    break
            info.update({
                "verified_adjacency": ok_adj,
                "verified_local_rule": ok_rule,
                "spatial_period": minsp,
                "center_trace_representative": ''.join(
                    str((syms[0] >> t) & 1) for t in range(T)),
                "W1_trace_representative": ''.join(
                    str((syms[-1] >> t) & 1) for t in range(T)),
            })
        cycles_info.append(info)
    return {
        "T": T,
        "vertices": n,
        "edges": edge_count,
        "scc_count": len(comps),
        "cyclic_scc_count": len(cyclic),
        "all_cyclic_sccs_simple_cycles": all(x.get("simple_directed_cycle", False) for x in cycles_info),
        "paths_between_distinct_cyclic_sccs": paths_between_cycles,
        "cyclic_cycles": cycles_info,
    }

def verify_ring12() -> dict:
    """Independent scalar replay of the two p=12 lifts used in the Lean file."""
    def parse(s: str) -> int:
        return sum((ch == '1') << i for i, ch in enumerate(s))
    records = []
    for label, state in [("pat12a", "000100111110"),
                         ("pat12a'", "001001111100")]:
        x = parse(state)
        rows = []
        for _ in range(12):
            rows.append(ring_string(x, 12))
            x = ring_step(x, 12)
        period3 = all(rows[t] == rows[t % 3] for t in range(12))
        center10 = ''.join(row[0] for row in rows[:11])
        west7 = ''.join(rows[0][11 - k] for k in range(7))
        w1_trace3 = ''.join(row[11] for row in rows[:3])
        records.append({
            "label": label,
            "initial_state_bit0_to_bit11": state,
            "period3": period3,
            "center_trace_t0_to_t10": center10,
            "W1_trace_t0_to_t2": w1_trace3,
            "west7_t0_W1_to_W7": west7,
            "in_SCC1_S2": west7 in {"0011000", "0011111", "0111001", "0111110"},
        })
    return {"period": 12, "records": records}

def main() -> None:
    # (A) Ring cycles p=1..20.
    ring_summary = {}
    ring_special_001 = []
    ring_special_011101 = []
    for p in range(1, 21):
        cycles = ring_cycles(p)
        nonzero = [c for c in cycles if any(c)]
        ring_summary[str(p)] = {
            "total_cycles": len(cycles),
            "nonzero_cycles": len(nonzero),
            "cycle_lengths": sorted(set(len(c) for c in cycles)),
        }
        for c in cycles:
            if not any(c):
                continue
            L = len(c)
            seqc = [bit(x, 0) for x in c]
            seqw = [bit(x, p - 1) for x in c]
            # Center exactly a cyclic phase of (001)^infinity.
            if L % 3 == 0:
                for phase in range(3):
                    if all(seqc[t] == (1 if (t + phase) % 3 == 2 else 0) for t in range(L)):
                        ring_special_001.append({
                            "p": p, "cycle_length": L, "phase": phase,
                            "W1_trace_one_period": ''.join(map(str, seqw)),
                            "state": ring_string(c[0], p),
                        })
                        break
            # W1 a cyclic phase of (011101)^infinity.
            if L % 6 == 0:
                base = [0, 1, 1, 1, 0, 1]
                for phase in range(6):
                    if all(seqw[t] == base[(t + phase) % 6] for t in range(L)):
                        ring_special_011101.append({
                            "p": p, "cycle_length": L, "phase": phase,
                            "state": ring_string(c[0], p)
                        })
                        break

    # (B) Temporal SFT T=1..10.
    sft = [temporal_sft(T) for T in range(1, 11)]

    # (C) Explicit p=12 lift replay.
    ring12 = verify_ring12()

    summary = {
        "coordinate_convention": "ring bit i = x(t,i); c=bit0; W1=bit p-1",
        "ring12_full_lifts": ring12,
        "ring_spatial_periods_1_to_20": ring_summary,
        "ring_cycles_center_001": ring_special_001,
        "ring_cycles_W1_011101_period6": ring_special_011101,
        "temporal_sft_T_1_to_10": sft,
    }
    canon = json.dumps(summary, sort_keys=True, separators=(',', ':'))
    digest = hashlib.sha256(canon.encode()).hexdigest()
    summary["summary_sha256"] = digest
    with open('temporal_orbits_summary.json', 'w') as f:
        json.dump(summary, f, indent=2, sort_keys=True)

    print('Ring cycles p=1..20:')
    for p in range(1, 21):
        s = ring_summary[str(p)]
        print(f"  p={p:2d}: cycles={s['total_cycles']:3d} nonzero={s['nonzero_cycles']:3d} lengths={s['cycle_lengths']}")
    print('Ring cycles whose center is a phase of (001)^infty:', len(ring_special_001))
    for rec in ring_special_001:
        print(' ', rec)
    print('Ring cycles whose W1 is a phase of (011101)^infty:', len(ring_special_011101))
    print('Temporal SFT T=1..10:')
    for r in sft:
        print(f"  T={r['T']:2d}: V={r['vertices']:7d} E={r['edges']:7d} "
              f"cyclicSCC={r['cyclic_scc_count']:2d} simple={r['all_cyclic_sccs_simple_cycles']} "
              f"cyclePaths={r['paths_between_distinct_cyclic_sccs']}")
        for c in r['cyclic_cycles']:
            if c['simple_directed_cycle']:
                print(f"    size={c['scc_vertices']:3d} sp={c['spatial_period']:3d} "
                      f"c={c['center_trace_representative']} W1={c['W1_trace_representative']}")
    print('Explicit p=12 lifts:')
    for rec in ring12['records']:
        print(' ', rec)
    print('summary_sha256 =', digest)

if __name__ == '__main__':
    main()
