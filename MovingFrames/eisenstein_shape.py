"""Phase 180: which per-factor shape fits? Input lines d ebit omega L X, with X = sum of p^(-1/3) over p | d
(eisenstein_ram.c with T = -2). Cells: omega (1..5, capped) x quintile of L x tercile of X within omega, so that
neither variable alone defines the cells. Fits c = A exp(b * L) and c = A exp(b * X) on the same cells; reports
best b, chi2 for each, and the difference chi2(X) - chi2(L)."""
import sys, math
from collections import defaultdict
byw = defaultdict(list)
for f in sys.argv[1:]:
    for line in open(f):
        d, e, w, L, X = line.split(); byw[min(int(w), 5)].append((int(d), int(e), float(L), float(X)))
cells = []
for w, rs in sorted(byw.items()):
    a = sorted(r[2] for r in rs); b = sorted(r[3] for r in rs)
    ca = [a[len(a)*q//5] for q in range(1, 5)]; cb = [b[len(b)*q//3] for q in range(1, 3)]
    acc = defaultdict(lambda: [0, 0, 0.0, 0.0, 0.0])
    for d, e, L, X in rs:
        t = acc[(sum(L >= c for c in ca), sum(X >= c for c in cb))]; t[0] += 1; t[1] += e; t[2] += d ** (-1/6); t[3] += L; t[4] += X
    for n, E, sd, L, X in acc.values():
        if n >= 300: cells.append((L/n, X/n, (n/3 - E)/sd, (n*2/9)**.5/sd))
def fit(k, beta):
    x = [math.exp(beta*c_[k]) for c_ in cells]; wt = [1/c_[3]**2 for c_ in cells]; y = [c_[2] for c_ in cells]
    A = sum(wi*xi*yi for wi, xi, yi in zip(wt, x, y))/sum(wi*xi*xi for wi, xi in zip(wt, x))
    return sum(wi*(yi - A*xi)**2 for wi, xi, yi in zip(wt, x, y)), A
res = []
for k, name in ((0, 'L = sum log r(p)'), (1, 'X = sum p^(-1/3)')):
    g = [i/400 for i in range(-400, 1601)]; ch = [fit(k, b)[0] for b in g]; i0 = min(range(len(g)), key=ch.__getitem__)
    res.append(ch[i0]); print(f'{name}: beta {g[i0]:.3f}, A {fit(k, g[i0])[1]:.4f}, chi2 {ch[i0]:.1f} on {len(cells)-2} df')
print(f'chi2(X) - chi2(L) = {res[1]-res[0]:+.1f}')
