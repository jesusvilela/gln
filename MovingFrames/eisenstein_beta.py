"""Phase 156: weighted least squares of cell coefficients c(omega, min(v3, 2)) on [1, omega - 1, v3]
(joint) and on [1, omega - 1] (omega only), with standard errors. Input: eisenstein_h3 --list lines.
Usage: eisenstein_beta.py FILE [FILE ...]"""
import sys   # pure Python (CI has no numpy)
from collections import defaultdict
A = defaultdict(lambda: [0, 0, 0.0])
for f in sys.argv[1:]:
    for line in open(f):
        t = line.split()
        if len(t) != 4 or not t[0].isdigit(): continue
        d, e, h, w = map(int, t); v = 0
        while h % 3 == 0: h //= 3; v += 1
        a = A[(min(w, 5), min(v, 2))]; a[0] += 1; a[1] += e; a[2] += d ** (-1/6)
rows = [(w, v, (n/3 - e)/s, s*s/(n*0.3*0.7), n) for (w, v), (n, e, s) in A.items() if n >= 300]
def inv(M):
    k = len(M); A = [row[:] + [float(i == j) for j in range(k)] for i, row in enumerate(M)]
    for i in range(k):
        piv = max(range(i, k), key=lambda r: abs(A[r][i])); A[i], A[piv] = A[piv], A[i]
        p = A[i][i]; A[i] = [x / p for x in A[i]]
        for r in range(k):
            if r != i:
                f = A[r][i]; A[r] = [x - f * y for x, y in zip(A[r], A[i])]
    return [row[k:] for row in A]
for name, X in (('joint', lambda w, v: [1, w - 1, v]), ('omega only', lambda w, v: [1, w - 1]),
                ('categorical (phase 158): 1, omega-1, [v3=1], [v3>=2]', lambda w, v: [1, w - 1, float(v == 1), float(v >= 2)])):
    xs = [X(w, v) for w, v, *_ in rows]; ys = [r[2] for r in rows]; ws = [r[3] for r in rows]; k = len(xs[0])
    N = [[sum(wt * x[i] * x[j] for x, wt in zip(xs, ws)) for j in range(k)] for i in range(k)]
    C = inv(N); g = [sum(wt * x[i] * y for x, y, wt in zip(xs, ys, ws)) for i in range(k)]
    b = [sum(C[i][j] * g[j] for j in range(k)) for i in range(k)]
    chi = sum(wt * (y - sum(bb * xx for bb, xx in zip(b, x)))**2 for x, y, wt in zip(xs, ys, ws))
    if k == 4: print(f'   v3>=2 minus v3=1: {b[3]-b[2]:.4f} +- {(C[2][2]+C[3][3]-2*C[2][3])**.5:.4f}')
    print(f'{name}: ' + ', '.join(f'{x:.4f} +- {C[i][i]**.5:.4f}' for i, x in enumerate(b)) + f'; chi2 {chi:.1f} on {len(rows) - k} df')
print(f'{sum(r[4] for r in rows)} d in {len(rows)} cells')
