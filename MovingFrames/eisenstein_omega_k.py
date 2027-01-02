"""Phase 170: least squares of the Eisenstein bit on [1, omega-1] and on [1, omega-1, K], K = number of the
ten primes at which eps is a cube (nontrivial conditions), with standard errors (homoscedastic).
Input: eisenstein_cube2 output (full mode, omega present). Usage: eisenstein_omega_k.py FILES"""
import sys
def solve(M, v):
    k = len(M); A = [row[:] + [v[i]] + [float(i == j) for j in range(k)] for i, row in enumerate(M)]
    for i in range(k):
        p = max(range(i, k), key=lambda r: abs(A[r][i])); A[i], A[p] = A[p], A[i]
        pv = A[i][i]; A[i] = [x/pv for x in A[i]]
        for r in range(k):
            if r != i: f = A[r][i]; A[r] = [x - f*y for x, y in zip(A[r], A[i])]
    return [A[i][k] for i in range(k)], [row[k+1:] for row in A]
S = [[0.0]*3 for _ in range(3)]; T = [0.0]*3; yy = n = 0
for f in sys.argv[1:]:
    for line in open(f):
        t = list(map(int, line.split())); e, w = t[1], t[2]
        x = [1.0, min(w, 6) - 1.0, float(sum(c == 1 for c in t[4:]))]
        for i in range(3):
            T[i] += x[i]*e
            for j in range(3): S[i][j] += x[i]*x[j]
        yy += e; n += 1
for name, idx in (('omega only', [0, 1]), ('omega and K', [0, 1, 2])):
    M = [[S[i][j] for j in idx] for i in idx]; v = [T[i] for i in idx]; b, C = solve(M, v)
    rss = yy - sum(bi*vi for bi, vi in zip(b, v)); s2 = rss/(n - len(idx))
    print(f'{name}: ' + ', '.join(f'{x:+.5f} +- {(s2*C[i][i])**.5:.5f}' for i, x in enumerate(b)))
print(f'{n} d')
