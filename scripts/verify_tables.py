"""Companion check for the paper "Zero has the most representations: fixed-length expansions
with one extra digit in the bases -n+i".

Notation: beta = -n+i, gamma = n+i, N = n^2+1, digits {0,...,N}.
A point x + p + q*gamma is encoded by its offset (p, q) relative to x.

1. Proof tables (Section 3): for every shape and every residue rho of x modulo beta, the
   children given by Lemma 2.1 are partitioned exactly as printed in the paper, and the
   resulting inequality between bounds holds for all m >= 1  (n = 1, and 2 <= n <= 40).
2. M_n(k) = g_k(0) = a_k (n = 1) or b_k (n >= 2): exact maximum over all of Z[i],
   by exhaustive enumeration (n = 1: k <= 18; n = 2: k <= 10; n = 3: k <= 7).
3. The family of points that tie with 0 (Proposition 4.2) versus the full set of maximizers.
Exact integer arithmetic only.   Usage:  python verify_tables.py
"""
from collections import Counter

# ---------------------------------------------------------------- sequences
def ext(parts, hi=200):
    """compositions into `parts`, extended to negative indices so that
    s_k = sum_p s_{k-p} holds for every k >= 0."""
    s = {0: 1}
    for k in range(1, hi + 1):
        s[k] = sum(s.get(k - p, 0) for p in parts)
    pm = max(parts)
    for k in range(pm - 1, -12, -1):
        s[k - pm] = s[k] - sum(s[k - p] for p in parts if p != pm)
    return s
A = ext([1, 3, 5])     # n = 1
B = ext([1, 3])        # n >= 2
assert [A[k] for k in range(-5, 1)] == [1, 0, 0, 0, 0, 1]
assert [B[k] for k in range(-3, 1)] == [1, 0, 0, 1]

# ---------------------------------------------------------------- shapes and bounds
SHAPES = {   # offsets (p, q) of x + p + q*gamma
    'S': [(0, 0)],
    'P': [(0, 0), (0, 1)],
    'Q': [(0, 0), (-1, 1)],
    'I': [(0, 0), (1, 0)],
    'A': [(0, 0), (1, 0), (0, 1)],
    'B': [(0, 0), (-1, 1), (0, 1)],
    'F': [(0, 0), (1, 0), (0, 1), (1, -1)],
}
BOUND1 = {'S': {0: 1}, 'P': {1: 1}, 'Q': {0: 1, -2: 1},
          'A': {1: 1, -1: 1}, 'B': {1: 1, -1: 1}, 'F': {2: 1}}          # in terms of a_{m+j}
BOUND2 = {'S': {0: 1}, 'P': {1: 1}, 'Q': {1: 1}, 'I': {0: 1, -1: 1},
          'A': {2: 1}, 'B': {2: 1}}                                   # in terms of b_{m+j}

# covering tables exactly as printed in the paper
TABLE1 = {0: dict(S='P', P='F', Q='A', A='F+S', B='F+S', F='F+Q'),
          1: dict(S='S', P='Q', Q='B', A='A+S', B='B+S', F='F+Q')}
TABLE2 = {'0':      dict(S='P', P='A', Q='A', I='P+S', A='A+S', B='I+Q'),
          'low':    dict(S='S', P='I', Q='I', I='S+S', A='I+S', B='I+S'),
          'N-2n':   dict(S='S', P='B', Q='I', I='S+S', A='B+S', B='I+P'),
          'N-2n+1': dict(S='S', P='Q', Q='B', I='S+S', A='Q+S', B='Q+P'),
          'high':   dict(S='S', P='Q', Q='Q', I='S+S', A='Q+S', B='Q+S'),
          'N-1':    dict(S='S', P='Q', Q='Q', I='P+S', A='P+Q', B='Q+S')}

def rtype(r, n):
    N = n * n + 1
    if r == 0: return '0'
    if r < N - 2 * n: return 'low'
    if r == N - 2 * n: return 'N-2n'
    if r == N - 2 * n + 1: return 'N-2n+1'
    if r == N - 1: return 'N-1'
    return 'high'

def children(offs, rho, n):
    """Lemma 2.1: x = beta*y + rho; the point x+p+q*gamma has s = rho+p+2nq."""
    N = n * n + 1
    c = Counter()
    for (p, q) in offs:
        s = rho + p + 2 * n * q
        if s % N:
            c[(q, -(s // N))] += 1
        else:
            c[(q, -(s // N))] += 1
            c[(q, -(s // N) + 1)] += 1
    return c

def partition(conf, names):
    """can the multiset conf be split into translates of the named shapes?"""
    if not names:
        return not +conf
    offs = SHAPES[names[0]]
    for pt in list(+conf):
        for anc in offs:
            t = (pt[0] - anc[0], pt[1] - anc[1])
            pts = Counter((t[0] + u, t[1] + v) for u, v in offs)
            if all(conf[x] >= k for x, k in pts.items()):
                rest = conf.copy(); rest.subtract(pts)
                if partition(+rest, names[1:]):
                    return True
    return False

def holds(seq, bounds, target, names):
    # bound_target(m) - sum bound_names(m-1) >= 0 for m = 1..150; the difference is a
    # combination of shifts of seq, hence satisfies the same recurrence with nonnegative
    # coefficients, so nonnegativity on any window of initial values propagates.
    def v(nm, m): return sum(c * seq[m + j] for j, c in bounds[nm].items())
    return all(v(target, m) - sum(v(x, m - 1) for x in names) >= 0 for m in range(1, 150))

def check_tables():
    # base case m = 0: distinct points, all bounds equal 1
    for n, bounds, seq in [(1, BOUND1, A), (2, BOUND2, B), (7, BOUND2, B)]:
        g = n + 1j
        for L in bounds:
            pts = {p + q * g for p, q in SHAPES[L]}
            assert len(pts) == len(SHAPES[L])
            assert sum(c * seq[j] for j, c in bounds[L].items()) == 1
    for rho in (0, 1):
        for L, cover in TABLE1[rho].items():
            names = cover.split('+')
            assert partition(children(SHAPES[L], rho, 1), names), (1, L, rho)
            assert holds(A, BOUND1, L, names), (1, L, rho)
    for n in range(2, 41):
        for rho in range(n * n + 1):
            for L, cover in TABLE2[rtype(rho, n)].items():
                names = cover.split('+')
                assert partition(children(SHAPES[L], rho, n), names), (n, L, rho)
                assert holds(B, BOUND2, L, names), (n, L, rho)

# ---------------------------------------------------------------- exhaustive enumeration
def enumerate_g(n, K):
    """yield (k, dict z -> g_k(z)) for k = 1..K (exact)."""
    import numpy as np
    N = n * n + 1
    X = np.zeros(1, np.int64); Y = np.zeros(1, np.int64); C = np.ones(1, np.int64)
    for k in range(1, K + 1):
        bx, by = -n * X - Y, X - n * Y                     # beta * (x + iy)
        key = np.concatenate([((bx + d) << 32) + (by + (1 << 31)) for d in range(N + 1)])
        u, inv = np.unique(key, return_inverse=True)
        C = np.bincount(inv, weights=np.tile(C, N + 1)).astype(np.int64)
        X, Y = u >> 32, (u & ((1 << 32) - 1)) - (1 << 31)
        yield k, X, Y, C

def check_maxima(n, K):
    N = n * n + 1
    seq = A if n == 1 else B
    beta = (-n, 1)
    def mul(z, w): return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])
    rows = []
    for k, X, Y, C in enumerate_g(n, K):
        M = int(C.max())
        g0 = int(C[(X == 0) & (Y == 0)][0])
        assert M == g0 == seq[k], (n, k, M, g0)
        am = {(int(X[i]), int(Y[i])) for i in (C == M).nonzero()[0]}
        pw = [(1, 0)]
        for _ in range(k): pw.append(mul(pw[-1], beta))
        S = (sum(p[0] for p in pw[:k]), sum(p[1] for p in pw[:k]))
        fam = set()
        for c1 in range(N):
            for c2 in range((n - 1) ** 2 + 1):
                z = (c1 * pw[k - 1][0] + (c2 * pw[k - 2][0] if k >= 2 else 0),
                     c1 * pw[k - 1][1] + (c2 * pw[k - 2][1] if k >= 2 else 0))
                fam.add(z); fam.add((N * S[0] - z[0], N * S[1] - z[1]))
        assert fam <= am, (n, k)
        rows.append((k, M, len(am), len(fam), fam == am))
    return rows

if __name__ == "__main__":
    check_tables()
    print("1. proof tables verified: n = 1, and every 2 <= n <= 40")
    for n, K in [(1, 18), (2, 10), (3, 7)]:
        rows = check_maxima(n, K)
        print(f"2-3. n = {n}: M(k) = g_k(0) for k <= {K}; maximizers (k, M, #all, #family, equal):")
        print("     ", rows)
    print("ALL CHECKS PASSED")
