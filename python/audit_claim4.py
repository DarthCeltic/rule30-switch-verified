#!/usr/bin/env python3
"""Adversarial finite audit of Rule 30/90/150/210 switch comparisons (Claim 4).

No files are written. Exit code 0 iff all finite checks pass.
"""
from itertools import product

# ---------------------------------------------------------------------------
# Exact elementary cellular automaton local rules (neighbourhood l,c,r).
# Rule number convention: 111,110,101,100,011,010,001,000 as bits 7..0.
# ---------------------------------------------------------------------------
def f30(l, c, r):   return l ^ (c | r)
def f90(l, c, r):   return l ^ r
def f150(l, c, r):  return l ^ c ^ r
def f210(l, c, r):  return l if c else (l ^ r)

RULES = {30: f30, 90: f90, 150: f150, 210: f210}

def computed_rule_number(f):
    n = 0
    for l, c, r in product([True, False], repeat=3):
        n = (n << 1) | int(f(l, c, r))
    return n

for wanted, f in RULES.items():
    got = computed_rule_number(f)
    assert got == wanted, (wanted, got)
print("ECA rule numbers verified:", {k: computed_rule_number(v) for k, v in RULES.items()})

# ---------------------------------------------------------------------------
# White-centre local seam laws.
# c' = f(W1, c, E1), E1' = f(c, E1, E2) at c = 0.
# ---------------------------------------------------------------------------
for rule, f in RULES.items():
    for w, e in product([False, True], repeat=2):
        c_next = f(w, False, e)
        assert w == (c_next ^ e), (rule, w, e, c_next)

print("\nWhite-centre W1 law: c'=f(W1,0,E1) => W1 = c' XOR E1 (all four rules).")
for rule, f in RULES.items():
    table = {(e, e2): f(False, e, e2) for e, e2 in product([False, True], repeat=2)}
    print(f"  rule {rule:3d}: E1' = f(0,E1,E2): {table}")

# ---------------------------------------------------------------------------
# Local (free-E2) counts on c(t)..c(t+w-1)=0, c(t+w)=1.
#   Rule 90/150: E1 sequence arbitrary -> 2^w W1 words.
#   Rule 30: E1 nondecreasing -> w+1 W1 words.
#   Rule 210: E1 has no adjacent 1s -> Fib(w+2) W1 words.
# W1 word maps from E1 prefix e[0..w-1] by
#   W1[i]=e[i] for i<w-1, W1[w-1]=1-e[w-1].
# ---------------------------------------------------------------------------
def to_w1(e):
    return e[:-1] + (1 - e[-1],)

def no11(seq):
    return all(not (seq[i] and seq[i+1]) for i in range(len(seq)-1))

def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a

def local_no11_count(w):
    return sum(1 for e in product([0, 1], repeat=w) if no11(e))

def local_monotone_count(w):
    return sum(1 for e in product([0, 1], repeat=w)
               if all(e[i] <= e[i+1] for i in range(w-1)))

# ---------------------------------------------------------------------------
# Actual east-cone count.  Because c(t)=0 for t=0..w-1, the east half-line
# evolution depends only on c(t) and on initial bits x(0,1..w).  Every W1
# prefix corresponds bijectively to its E1 prefix.  All four rules are
# left-permutive, so any such east-half cone can be extended to the west by
# choosing W1 and solving for W2,W3,... uniquely.  Therefore the image size
# over 2^w east initial rows is the exact count of W1 prefixes realizable in
# an actual two-sided finite cone (and in a full two-sided orbit by locality).
# ---------------------------------------------------------------------------
def actual_e1_words(rule, w):
    f = RULES[rule]
    got = set()
    for mask in range(1 << w):
        arr = [0] + [(mask >> (i - 1)) & 1 for i in range(1, w + 1)]
        seq = 0
        for t in range(w):
            seq |= arr[1] << t
            if t < w - 1:
                nxt = arr[:]
                for i in range(1, w - t):
                    left = 0 if i == 1 else arr[i - 1]
                    right = arr[i + 1]
                    nxt[i] = f(left, arr[i], right)
                arr = nxt
        got.add(seq)
    out = []
    for mask in got:
        out.append(tuple((mask >> i) & 1 for i in range(w)))
    return out

# Formula observed for Rule 210 actual east cones (checked below through 18).
def formula_210(w):
    if w % 2 == 0:
        return (1 << (w // 2 + 1)) - 1
    return 3 * (1 << (w // 2)) - 1

print("\nLocal free-E2 upper bounds vs actual two-sided cone counts:")
print("w | R90/150 actual | R30 local=actual | R210 local Fib(w+2) | R210 actual | formula")
max_check = 12
for w in range(1, max_check + 1):
    c90 = len(actual_e1_words(90, w))
    c150 = len(actual_e1_words(150, w))
    c30 = len(actual_e1_words(30, w))
    c210 = len(actual_e1_words(210, w))
    assert c90 == c150 == (1 << w)
    assert c30 == local_monotone_count(w) == w + 1
    assert local_no11_count(w) == fib(w + 2)
    assert c210 == formula_210(w), (w, c210, formula_210(w))
    print(f"{w:2d} | {c90:5d}/{c150:5d}    | {c30:3d}              | "
          f"{fib(w+2):4d}               | {c210:4d}        | {formula_210(w):4d}")

# Extra verification of the Rule-210 actual-count recurrence to w=18.
for w in range(13, 19):
    c210 = len(actual_e1_words(210, w))
    assert c210 == formula_210(w), (w, c210, formula_210(w))
print("Rule-210 actual counts match 2^{m+1}-1 (even w=2m) / 3*2^m-1 (odd w=2m+1) through w=18.")

# ---------------------------------------------------------------------------
# Explicit counterexamples / missing-hypothesis checks.
# ---------------------------------------------------------------------------
# (a) W1 = 011 has adjacent ones yet is locally admissible for Rule 210
#     on centre 0001 with E1=010 and E2(0)=1.
c = (0, 0, 0, 1)
w1 = (0, 1, 1)
e1 = (0, 1, 0)
e2_0 = 1
assert all(f210(w1[t], c[t], e1[t]) == c[t+1] for t in range(3))
assert f210(c[0], e1[0], e2_0) == e1[1]
assert f210(c[1], e1[1], 0) == e1[2]
print("\nCounterexample to 'W1 itself has no 11' for Rule 210:")
print("  centre 0001, W1=011, E1=010, E2(0)=1 passes every local seam equation.")
assert any('11' in ''.join(map(str, to_w1(e))) for e in product([0,1], repeat=3) if no11(e))

# (b) The local no-11 condition on E1 is not sufficient for an actual Rule210 orbit.
#     Centre 00001, W1=1000 <-> E1=1001 (no adjacent ones), but impossible.
w = 4
target_w1 = (1, 0, 0, 0)
target_e1 = (1, 0, 0, 1)
assert no11(target_e1)
assert to_w1(target_e1) == target_w1
actual_w1 = {to_w1(e) for e in actual_e1_words(210, w)}
assert target_w1 not in actual_w1
print("Counterexample to tightness of local Fibonacci count for Rule 210:")
print("  w=4, centre 00001, W1=1000 (E1=1001) has no adjacent E1 ones but is NOT realizable.")
print("  actual R210 W1 words for w=4:", sorted(''.join(map(str, x)) for x in actual_w1))

# (c) Actual Rule210 orbit witness for W1=011 (w=3, centre 0001).
# Initial row positions -3..3: 1 1 0 0 0 1 0, zeros elsewhere.
def evolve_interval(init, T):
    # init maps Z -> 0/1; only the finite causal cone is displayed.
    row = dict(init)
    rows = []
    for t in range(T + 1):
        rows.append(row)
        lo = min(row) - 1
        hi = max(row) + 1
        row = {i: f210(row.get(i-1, 0), row.get(i, 0), row.get(i+1, 0))
               for i in range(lo, hi+1)}
    return rows

init = {-3:1, -2:1, -1:0, 0:0, 1:0, 2:1, 3:0}
rows = evolve_interval(init, 3)
centers = tuple(rows[t][0] for t in range(4))
w1s = tuple(rows[t][-1] for t in range(3))
assert centers == (0, 0, 0, 1), centers
assert w1s == (0, 1, 1), w1s
print("  Actual Rule210 finite-cone witness for W1=011: centres", centers, "W1", w1s)

# (d) Rule90/150 are completely unconstrained W1 for every binary centre word
#     (finite check for all centre tails of length N<=3; Lean proves permutivity).
def solve_w1(rule, c, e1):
    f = RULES[rule]
    vals = [w for w in (0,1) if f(w, c, e1) == 1]  # unused helper
    return vals

def w1_exists_for_center(rule, center, w1):
    f = RULES[rule]
    # Enumerate east initial row length N and compute E1; W1 must match.
    N = len(center) - 1
    for east in product([0, 1], repeat=N):
        arr = [0] + list(east)
        e1s = []
        for t in range(N):
            e1s.append(arr[1])
            if t < N - 1:
                nxt = arr[:]
                for i in range(1, N - t):
                    left = center[t] if i == 1 else arr[i - 1]
                    nxt[i] = f(left, arr[i], arr[i + 1])
                arr = nxt
        # For R90/R150, W1(t) is uniquely c(t+1) XOR c(t)^? XOR E1(t).
        if rule == 90:
            got = tuple(center[t+1] ^ e1s[t] for t in range(N))
        elif rule == 150:
            got = tuple(center[t+1] ^ center[t] ^ e1s[t] for t in range(N))
        else:
            continue
        if got == w1:
            return True
    return False

for rule in (90, 150):
    N = 3
    for tail in product([0,1], repeat=N):
        center = (0,) + tail
        for w1 in product([0,1], repeat=N):
            assert w1_exists_for_center(rule, center, w1), (rule, center, w1)
print("\nRule 90 and 150: every W1 word occurs for every centre word (exhaustive N<=3; Lean proves general permutivity).")

# ---------------------------------------------------------------------------
# Entropy comparison caveats.
# ---------------------------------------------------------------------------
import math
phi = (1 + math.sqrt(5)) / 2
print("\nAsymptotic rates (bits per white-run tick):")
print(f"  local Rule210 Fibonacci upper bound: log2(phi) = {math.log2(phi):.6f}")
print(f"  observed actual Rule210 finite-cone counts: 1/2 = 0.500000")
print(f"  Rule30 local/actual white-run count (w+1): -> 0")
print(f"  claimed Rule30 2-state entropy: log2(339/250) = {math.log2(339/250):.6f}")
print("Both 0.5 and log2(phi) exceed log2(339/250) (~0.4394), so Claim 4's qualitative")
print("comparison is not overturned, but the Fibonacci description is not tight for full Rule210 orbits.")
print("\nALL CLAIM-4 FINITE CHECKS PASSED.")
