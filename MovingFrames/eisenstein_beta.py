"""Phase 156: weighted least squares of cell coefficients c(omega, min(v3, 2)) on [1, omega - 1, v3]
(joint) and on [1, omega - 1] (omega only), with standard errors. Input: eisenstein_h3 --list lines.
Usage: eisenstein_beta.py FILE [FILE ...]"""
import sys, numpy as np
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
for name, X in (('joint', lambda w, v: [1, w - 1, v]), ('omega only', lambda w, v: [1, w - 1])):
    M = np.array([X(w, v) for w, v, *_ in rows], float); y = np.array([r[2] for r in rows]); W = np.diag([r[3] for r in rows])
    C = np.linalg.inv(M.T @ W @ M); b = C @ M.T @ W @ y; chi = float((y - M @ b) @ W @ (y - M @ b))
    print(f'{name}: ' + ', '.join(f'{x:.4f} +- {s:.4f}' for x, s in zip(b, np.sqrt(np.diag(C)))) + f'; chi2 {chi:.1f} on {len(rows) - len(b)} df')
print(f'{sum(r[4] for r in rows)} d in {len(rows)} cells')
