"""Phase 174: cells = omega (1..5, capped) x quintile of L within omega (cut points from L alone). Per cell
c = (n/3 - E)/sum d^(-1/6), SE = sqrt(n*2/9)/sum d^(-1/6). Fits (a) c = A exp(beta L) over all cells by weighted
least squares (grid in beta, A analytic), with SE from chi2 + 1; (b) within-omega slope gamma in c = a_omega + gamma*L.
Phase 175: optional first argument --dbins K: cells become omega x d-bin (K equal-count bins by d) x L quintile
within bin, and the within-slope fit uses one intercept per (omega, bin).
Usage: eisenstein_ram.py [--dbins K] FILES"""
import sys, math
from collections import defaultdict
K = 1; args = sys.argv[1:]
if args and args[0] == '--dbins': K = int(args[1]); args = args[2:]
rows = []
for f in args:
    for line in open(f):
        d, e, w, L = line.split(); rows.append((int(d), int(e), min(int(w), 5), float(L)))
rows.sort(key=lambda r: r[0]); dc = [rows[len(rows)*q//K][0] for q in range(1, K)]
byw = defaultdict(list)
for r in rows: byw[(r[2], sum(r[0] >= c for c in dc))].append(r)
cells = []
for w, rs in sorted(byw.items()):
    Ls = sorted(r[3] for r in rs); cuts = [Ls[len(Ls)*q//5] for q in range(1, 5)]
    acc = [[0, 0, 0.0, 0.0] for _ in range(5)]
    for d, e, _, L in rs:
        q = sum(L >= c for c in cuts); a = acc[q]; a[0] += 1; a[1] += e; a[2] += d ** (-1/6); a[3] += L
    for n, E, s, Ls_ in acc:
        if n >= 300: cells.append((w, Ls_/n, (n/3 - E)/s, (n*2/9)**.5/s, n))   # w is (omega, d-bin)
for w, L, c, se, n in cells: print(f'omega, d-bin {w}: {n} d, mean L {L:.4f}, c = {c:.3f} +- {se:.3f}')
def fit(beta):
    x = [math.exp(beta*L) for _, L, *_ in cells]; wt = [1/se**2 for *_, se, _ in cells]; y = [c for _, _, c, _, _ in cells]
    A = sum(wi*xi*yi for wi, xi, yi in zip(wt, x, y))/sum(wi*xi*xi for wi, xi in zip(wt, x))
    return sum(wi*(yi - A*xi)**2 for wi, xi, yi in zip(wt, x, y)), A
grid = [i/200 for i in range(-400, 1201)]; ch = [fit(b)[0] for b in grid]; i0 = min(range(len(grid)), key=ch.__getitem__)
lo = [b for b, c in zip(grid, ch) if c <= ch[i0] + 1]; b0 = grid[i0]
print(f'model c = A exp(beta L): beta = {b0:.3f} (68% range {min(lo):.3f} .. {max(lo):.3f}), A = {fit(b0)[1]:.4f}, chi2 {ch[i0]:.1f} on {len(cells)-2} df; at beta = 1: chi2 {fit(1.0)[0]:.1f}')
ws = sorted({w for w, *_ in cells if w[0] >= 2}); k = 1 + len(ws)
import itertools
X = [[float(w == v) for v in ws] + [L] for w, L, *_ in cells if w[0] >= 2]; Y = [c for w, L, c, *_ in cells if w[0] >= 2]; Wt = [1/se**2 for w, L, c, se, n in cells if w[0] >= 2]
N = [[sum(wt*x[i]*x[j] for x, wt in zip(X, Wt)) for j in range(k)] for i in range(k)]; g = [sum(wt*x[i]*y for x, y, wt in zip(X, Y, Wt)) for i in range(k)]
A_ = [row[:] + [gi] + [float(i == j) for j in range(k)] for i, (row, gi) in enumerate(zip(N, g))]
for i in range(k):
    p = max(range(i, k), key=lambda r: abs(A_[r][i])); A_[i], A_[p] = A_[p], A_[i]; pv = A_[i][i]; A_[i] = [x/pv for x in A_[i]]
    for r in range(k):
        if r != i: f = A_[r][i]; A_[r] = [x - f*y for x, y in zip(A_[r], A_[i])]
gam, segam = A_[k-1][k], A_[k-1][k+1+k-1]**.5
cbar = sum(c/se**2 for w, L, c, se, n in cells if w[0] >= 2)/sum(1/se**2 for w, L, c, se, n in cells if w[0] >= 2)
print(f'within-omega slope gamma = {gam:.3f} +- {segam:.3f} ({gam/segam:+.2f} SE); proportional-model value ~ mean c = {cbar:.3f}')
# Phase 177: fit c = A exp(beta L) on composite cells (omega >= 2) only; predict the omega = 1 (prime) cells.
comp = [c_ for c_ in cells if (c_[0][0] if isinstance(c_[0], tuple) else c_[0]) >= 2]
prim = [c_ for c_ in cells if (c_[0][0] if isinstance(c_[0], tuple) else c_[0]) == 1]
def fitc(beta):
    x = [math.exp(beta*L) for _, L, *_ in comp]; wt = [1/se**2 for *_, se, _ in comp]; y = [c for _, _, c, _, _ in comp]
    A = sum(wi*xi*yi for wi, xi, yi in zip(wt, x, y))/sum(wi*xi*xi for wi, xi in zip(wt, x)); return sum(wi*(yi - A*xi)**2 for wi, xi, yi in zip(wt, x, y)), A
chc = [fitc(b)[0] for b in grid]; j0 = min(range(len(grid)), key=chc.__getitem__); bc = grid[j0]; Ac = fitc(bc)[1]
okb = [b for b, c in zip(grid, chc) if c <= chc[j0] + 1]
if prim:
    wsum = sum(1/se**2 for *_, se, _ in prim); cp = sum(c/se**2 for _, _, c, se, _ in prim)/wsum; sp = wsum**-.5
    Lp = sum(L/se**2 for _, L, _, se, _ in prim)/wsum
    preds = [fitc(b)[1]*math.exp(b*Lp) for b in okb]
    pr = Ac*math.exp(bc*Lp); spr = (max(preds) - min(preds))/2
    print(f'composite-only fit: beta {bc:.3f} ({min(okb):.3f} .. {max(okb):.3f}), A {Ac:.4f}; prime cells: c = {cp:.4f} +- {sp:.4f}; predicted {pr:.4f} +- {spr:.4f}; difference {(cp-pr)/(sp**2+spr**2)**.5:+.2f} SE')
