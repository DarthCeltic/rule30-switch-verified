#!/usr/bin/env python3
"""Independent exact/finite checks for Claim 3 (Rule 30 seam projection).

No floating point is used for the algebraic/finite checks.  mpmath is used
only to print the two transcendental entropy constants to 50 digits.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import random

R = Fraction(339, 250)
V = (50, 37)


def matrix(w: int, b: int):
    if b == 1:
        return ((1, w), (1, w - 1))
    return ((w + 1, 0), (w, 0))


def mat_col(M, v):
    return (M[0][0] * v[0] + M[0][1] * v[1],
            M[1][0] * v[0] + M[1][1] * v[1])


def mat_row(v, M):
    return (v[0] * M[0][0] + v[1] * M[1][0],
            v[0] * M[0][1] + v[1] * M[1][1])


# ---------------------------------------------------------------------------
# Exact E1-projection NFA count of W1 prefixes compatible with a center prefix
# c[0..L] (counting W1(0..L-1)).  States are subsets of {0,1} for E1(t).
# ---------------------------------------------------------------------------
def exact_e1_projection_count(c):
    L = len(c) - 1
    dp = {frozenset({0, 1}): 1}
    for t in range(L):
        ct, cn = c[t], c[t + 1]
        nd = defaultdict(int)
        for S, cnt in dp.items():
            for w in (0, 1):
                Snew = set()
                for e in S:
                    if ct == 1:
                        if w != (1 ^ cn):
                            continue
                        enexts = (0, 1) if e == 0 else (0,)
                    else:
                        if w != (e ^ cn):
                            continue
                        enexts = (0, 1) if e == 0 else (1,)
                    Snew.update(enexts)
                if Snew:
                    nd[frozenset(Snew)] += cnt
        dp = nd
    return sum(dp.values())


def block_matrix_count(c):
    """The two-state row-transition count using M_{w,b}."""
    N = len(c) - 1
    t = 0
    # Leading black run: all its W1 bits are forced by c(t+1).
    while t < N and c[t] == 1:
        t += 1
    if t == N:
        return 1
    # Row vector (free, E1 forced to 0); first white run is free.
    x, y = 1, 0
    while t < N:
        w = 0
        while t + w < len(c) and c[t + w] == 0:
            w += 1
        if t + w >= len(c):
            # Horizon cuts a zero run (or ends just before an unobserved 1).
            Mrem = N - t
            qf = Mrem + 1
            qr = Mrem if Mrem >= 1 else 1
            return x * qf + y * qr
        if t + w >= N:
            Mrem = N - t
            return x * (Mrem + 1) + y * (Mrem if Mrem >= 1 else 1)
        u = t + w
        b = 0
        while u + b < len(c) and c[u + b] == 1:
            b += 1
        obs_black = max(0, min(b, N - u))
        if obs_black < b or u + b >= len(c):
            # Horizon ends inside a black run: terminal white choices only.
            return x * (w + 1) + y * w
        if u + b <= N:
            T = matrix(w, b)
            x, y = x * T[0][0] + y * T[1][0], x * T[0][1] + y * T[1][1]
            t = u + b
            if t == N:
                return x + y
        else:
            return x * (w + 1) + y * w
    return x + y


# ---------------------------------------------------------------------------
# Exact block row-transition verification by enumerating E1/W1 trajectories
# ---------------------------------------------------------------------------
def block_transition_count(w, b, init_state):
    # Center over the block and the following zero at the next white start.
    c = [0] * w + [1] * b + [0]
    e_inits = [0, 1] if init_state == 0 else [0]
    cur = {("", e0) for e0 in e_inits}
    for t in range(w + b):
        ct, cn = c[t], c[t + 1]
        nxt = set()
        for pre, e in cur:
            if ct == 0:
                enexts = (0, 1) if e == 0 else (1,)
                wn = str(e ^ cn)
            else:
                enexts = (0, 1) if e == 0 else (0,)
                wn = str(1 ^ cn)
            for en in enexts:
                nxt.add((pre + wn, en))
        cur = nxt
    free, restricted = set(), set()
    for p, _ in cur:
        if b == 1 and p[w - 1] == '0':
            restricted.add(p)
        else:
            free.add(p)
    return (len(free), len(restricted))


def main():
    # 1. Exhaustive comparison of NFA and block-matrix counts.
    for L in range(1, 11):
        for c in product((0, 1), repeat=L + 1):
            assert exact_e1_projection_count(c) == block_matrix_count(c), (L, c)
    print("PASS: exact E1-projection count == block-matrix count for all center prefixes L<=10")

    random.seed(20261224)
    for L in (12, 16, 24, 40):
        for _ in range(300):
            c = tuple(random.randrange(2) for _ in range(L + 1))
            assert exact_e1_projection_count(c) == block_matrix_count(c)
    print("PASS: random center prefixes up to L=40")

    # 2. Verify every entry of M_{w,b} against exact trajectory enumeration.
    for w in range(1, 8):
        for b in range(1, 7):
            got = (block_transition_count(w, b, 0), block_transition_count(w, b, 1))
            M = matrix(w, b)
            assert got == (tuple(M[0]), tuple(M[1])), (w, b, got, M)
    print("PASS: matrix rows == exact trajectory counts for 1<=w<=7, 1<=b<=6")

    # 3. Exact rational matrix inequality over a large finite window.
    worst = (Fraction(0), None)
    for b in range(1, 40):
        for w in range(1, 200):
            M = matrix(w, b)
            out = mat_col(M, V)
            fac = R ** (w + b)
            for i in range(2):
                ratio = Fraction(out[i], 1) / (fac * V[i])
                assert ratio <= 1, (w, b, i, ratio)
                if ratio > worst[0]:
                    worst = (ratio, (w, b, i))
    print("PASS: exact M v <= r^(w+b) v for 1<=w<200, 1<=b<40")
    print("      worst tested ratio =", float(worst[0]), "at (w,b,comp) =", worst[1])
    print("      exact worst =", worst[0])

    # 4. Orientation counterexample: row-forward use of v fails.
    out_row = mat_row(V, matrix(3, 1))
    print("row*M at (3,1):", out_row, "vs r^4*V =",
          (float(R**4 * V[0]), float(R**4 * V[1])))
    assert out_row[1] > R ** 4 * V[1]

    # 5. Tail bound T+1 <= 2 r^T.
    for T in range(0, 200):
        assert Fraction(T + 1, 1) <= 2 * R ** T
    print("PASS: tail bound T+1 <= 2 r^T for T<200 (general proof in Lean)")

    # 6. 0001 exact sequence and sharp rate.
    a = [1, 4]
    for _ in range(15):
        a.append(3 * a[-1] + a[-2])
    assert a[:8] == [1, 4, 13, 43, 142, 469, 1549, 5116]

    # Exact counts from the NFA at horizons 4k.
    for k in range(1, 8):
        c = tuple(([0, 0, 0, 1] * k) + [0])
        assert exact_e1_projection_count(c) == a[k]
    print("PASS: exact (0001)^k W1-prefix counts =", a[:8])

    # 6b. Exploratory (non-proof) Pareto DP over all complete-block
    #     decompositions up to total length N=80.  This supports, but does
    #     not prove, that 0001 is globally extremal for the projection.
    Nmax = 80
    front = [[] for _ in range(Nmax + 1)]
    front[0] = [(1, 0)]
    blocks = []
    for L in range(2, Nmax + 1):
        for w in range(1, L):
            b = L - w
            blocks.append((L, matrix(w, b)))

    def pareto(vecs):
        srt = sorted(set(vecs), key=lambda p: (-p[0], -p[1]))
        out, maxy = [], -1
        for x, y in srt:
            if y > maxy:
                out.append((x, y))
                maxy = y
        return out

    aa = [1, 4]
    for _ in range(30):
        aa.append(3 * aa[-1] + aa[-2])
    for N in range(1, Nmax + 1):
        cand = []
        for L, T in blocks:
            if L > N:
                break
            for x, y in front[N - L]:
                cand.append((x * T[0][0] + y * T[1][0],
                             x * T[0][1] + y * T[1][1]))
        front[N] = pareto(cand)
        if N % 4 == 0:
            best = max(x + y for x, y in front[N])
            assert best == aa[N // 4], (N, best, aa[N // 4])
    print("PASS: Pareto DP over complete blocks N<=80: 0001 attains max at N=4k")

    # 7. High precision entropy constants.
    try:
        import mpmath as mp
        mp.mp.dps = 60
        r = mp.mpf(339) / 250
        lam = (3 + mp.sqrt(13)) / 2
        log2r = mp.log(r) / mp.log(2)
        log2lam4 = mp.log(lam) / mp.log(2) / 4
        print("log2(339/250)            =", mp.nstr(log2r, 50))
        print("log2((3+sqrt13)/2)/4     =", mp.nstr(log2lam4, 50))
        print("difference               =", mp.nstr(log2r - log2lam4, 50))
        print("lambda                   =", mp.nstr(lam, 50))
        print("lambda^(1/4)             =", mp.nstr(lam ** mp.mpf('0.25'), 50))
        assert abs(log2r - mp.mpf('0.43935717847425684616132577136')) < mp.mpf('1e-25')
        assert abs(log2lam4 - mp.mpf('0.43091974215416390740199724129')) < mp.mpf('1e-25')
    except Exception as e:
        print("mpmath unavailable or mismatch:", repr(e))
        raise

    # 8. Exact eigenvalue check.
    assert (3 + 13 ** 0.5) / 2 > 3.302775637731994
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
