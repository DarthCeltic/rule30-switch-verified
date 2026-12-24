#!/usr/bin/env python3
"""Exhaustive local audit of Rule 30 seam Claims 1 and 2.

Rule 30: F(l,c,r) = l XOR (c OR r), booleans as 0/1.
Seam equations (center c(t)=x(t,0), W1=x(t,-1), E1=x(t,1), E2=x(t,2)):
    c(t+1)  = W1(t) XOR (c(t) OR E1(t))
    E1(t+1) = c(t)  XOR (E1(t) OR E2(t))
"""
from itertools import product
import json

# ---------- Claim 1 ----------
def claim1_possible_w1(w):
    """All W1 words length w compatible with c(0..w-1)=0, c(w)=1.

    Enumerate E1 values on times 0..w; E1 is forced nondecreasing on the
    white run by c(i)=0. W1_i is then forced by the center equation, and an
    E2 witness for each E1 step is checked explicitly.
    """
    c = [0] * w + [1]
    out = set()
    for e1 in product((0, 1), repeat=w + 1):
        w1 = tuple(c[i + 1] ^ (c[i] | e1[i]) for i in range(w))
        ok = True
        for i in range(w):
            opts = [e2 for e2 in (0, 1) if c[i] ^ (e1[i] | e2) == e1[i + 1]]
            if not opts:
                ok = False
                break
        if ok:
            out.add(w1)
    return out

def predicted_set(w):
    out = set()
    for v in product((0, 1), repeat=w):
        if any(v[i] > v[i + 1] for i in range(w - 2)):
            continue
        if w >= 2 and v[w - 2] > 1 - v[w - 1]:
            continue
        out.add(v)
    return out

claim1_counts = {}
print("Claim 1: white run 0^w 1 -> distinct compatible W1 words")
for w in range(1, 13):
    S = claim1_possible_w1(w)
    assert len(S) == w + 1, (w, len(S))
    assert S == predicted_set(w), w
    claim1_counts[str(w)] = len(S)
    print(f"  w={w:2d} count={len(S):3d} = w+1, equals predicted chain set")
for w in range(1, 11):
    assert claim1_possible_w1(w) == predicted_set(w)
print("Claim 1: every chain-compatible word is locally realizable (w<=12).")

# ---------- Claim 2 ----------
VARS = ('c0','c1','c2','c3','w0','w1','w2','e0','e1','e2','f0','f1')
def all_claim2_local():
    sols = []
    for bits in product((0,1), repeat=len(VARS)):
        s = dict(zip(VARS,bits))
        c0,c1,c2,c3 = s['c0'],s['c1'],s['c2'],s['c3']
        w0,w1,w2 = s['w0'],s['w1'],s['w2']
        e0,e1,e2 = s['e0'],s['e1'],s['e2']
        f0,f1 = s['f0'],s['f1']
        if c1 != w0 ^ (c0 | e0): continue
        if c2 != w1 ^ (c1 | e1): continue
        if c3 != w2 ^ (c2 | e2): continue
        if e1 != c0 ^ (e0 | f0): continue
        if e2 != c1 ^ (e1 | f1): continue
        sols.append(s)
    return sols

ALL = all_claim2_local()
print(f"\nClaim 2: total local seam solutions over 12 bits = {len(ALL)}")

HYPS = dict(c0=0, c1=1, c2=0, w0=0)
def filt(s, hyps): return all(s[k]==v for k,v in hyps.items())

S = [s for s in ALL if filt(s, HYPS)]
print(f"Under hypotheses c0=0,c1=1,c2=0,w0=0: {len(S)} solutions")
print("  E1(tB-1)=e0 values:", sorted({s['e0'] for s in S}))
print("  E1(tB)  =e1 values:", sorted({s['e1'] for s in S}))
print("  E1(tB+1)=e2 values:", sorted({s['e2'] for s in S}))
print("  w2==c3 for all:", all(s['w2']==s['c3'] for s in S))
print("  extra forced W1(tB)=w1 values:", sorted({s['w1'] for s in S}))
print("  c3 values:", sorted({s['c3'] for s in S}), " w2 values:", sorted({s['w2'] for s in S}))

# Necessity: drop one hypothesis at a time
necessity = {}
print("\nHypothesis necessity (conclusion = e0=1 & e1=1 & e2=0 & w2=c3):")
for drop in HYPS:
    h = {k:v for k,v in HYPS.items() if k != drop}
    T = [s for s in ALL if filt(s,h)]
    bad = [s for s in T if not (s['e0']==1 and s['e1']==1 and s['e2']==0 and s['w2']==s['c3'])]
    # count bad by component
    print(f"  drop {drop}: |solutions|={len(T):4d}, counterexamples to full conclusion={len(bad):4d}; "
          f"bad e0={sum(s['e0']!=1 for s in T)}, bad e1={sum(s['e1']!=1 for s in T)}, "
          f"bad e2={sum(s['e2']!=0 for s in T)}, bad w2!=c3={sum(s['w2']!=s['c3'] for s in T)}")
    necessity[drop] = {
        "solutions": len(T),
        "counterexamples_to_full_conclusion": len(bad),
        "bad_e0": sum(s['e0']!=1 for s in T),
        "bad_e1": sum(s['e1']!=1 for s in T),
        "bad_e2": sum(s['e2']!=0 for s in T),
        "bad_w2_ne_c3": sum(s['w2']!=s['c3'] for s in T),
        "sample_counterexample": {k: bad[0][k] for k in VARS} if bad else None,
    }
    if bad:
        print("    sample counterexample:", {k:bad[0][k] for k in VARS})

# ---------- Full Rule 30 cones (sharpness check) ----------
def full_ca_realizable(w):
    """Enumerate all initial rows on [-w,w], evolve Rule 30 exactly ``w+1``
    steps with zero boundary, and collect W1(0..w-1) for center word 0^w 1."""
    L = 2 * w + 1
    out = set()
    for bits in product((0, 1), repeat=L):
        arr = {i - w: bits[i] for i in range(L)}
        ok = True
        w1 = []
        for t in range(w + 1):
            if t < w:
                if arr[0] != 0:
                    ok = False
                    break
                w1.append(arr[-1])
            else:
                if arr[0] != 1:
                    ok = False
                    break
            nxt = {}
            r = w - (t + 1)
            for i in range(-r, r + 1):
                nxt[i] = arr.get(i - 1, 0) ^ (arr.get(i, 0) | arr.get(i + 1, 0))
            arr = nxt
        if ok:
            out.add(tuple(w1))
    return out

full_ca_counts = {}
print("\nClaim 1 sharpness: full Rule 30 initial-row enumeration on [-w,w]")
for w in range(1, 7):
    SF = full_ca_realizable(w)
    full_ca_counts[str(w)] = len(SF)
    print(f"  w={w} full-CA realizable W1 words = {len(SF)} (local expected w+1={w+1})")
    assert len(SF) == w + 1

out = {
    "claim1_counts_w1_to_12": claim1_counts,
    "claim1_formula": "count = w+1; equals prefix-nondecreasing plus final <= not relation",
    "claim1_full_rule30_ca_realizable_counts_w1_to_6": full_ca_counts,
    "claim2_total_local_solutions": len(ALL),
    "claim2_solutions_under_hypotheses": len(S),
    "claim2_forced_e0": sorted({s['e0'] for s in S}),
    "claim2_forced_e1": sorted({s['e1'] for s in S}),
    "claim2_forced_e2": sorted({s['e2'] for s in S}),
    "claim2_forced_w2_eq_c3": all(s['w2']==s['c3'] for s in S),
    "claim2_extra_forced_w1": sorted({s['w1'] for s in S}),
    "claim2_hypothesis_necessity": necessity,
}
with open('audit_results.json','w') as f:
    json.dump(out, f, indent=2, sort_keys=True)
print("\nwrote audit_results.json")
