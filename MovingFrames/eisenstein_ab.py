"""Phase 181: free exponents on the two factors of the Taniguchi-Thorne ratio. Input lines d ebit omega L U V, with
U = sum log(1+x), V = sum log(1-x), x = p^(-1/3), over p | d (eisenstein_ram.c with T = -4). r(p) is
(1+x)^2 (1-x) up to 1 + O(1/p) factors, so beta L ~ 2 beta U + beta V, a ratio a/b = 2. Cells: omega (1..5) x
quintile of U x tercile of V within omega. Fit c = A exp(a U + b V); report a, b, a - 2b with SEs from the chi2
curvature, and beta for the one-parameter model c = A exp(beta L) on the same cells."""
import sys, math
from collections import defaultdict
byw = defaultdict(list)
for f in sys.argv[1:]:
    for line in open(f):
        d, e, w, L, U, V = line.split(); byw[min(int(w), 5)].append((int(d), int(e), float(L), float(U), float(V)))
cells = []
for w, rs in sorted(byw.items()):
    a = sorted(r[3] for r in rs); b = sorted(r[4] for r in rs)
    ca = [a[len(a)*q//5] for q in range(1, 5)]; cb = [b[len(b)*q//3] for q in range(1, 3)]
    acc = defaultdict(lambda: [0, 0, 0.0, 0.0, 0.0, 0.0])
    for d, e, L, U, V in rs:
        t = acc[(sum(U >= c for c in ca), sum(V >= c for c in cb))]; t[0] += 1; t[1] += e; t[2] += d ** (-1/6); t[3] += L; t[4] += U; t[5] += V
    for n, E, sd, L, U, V in acc.values():
        if n >= 300: cells.append((L/n, U/n, V/n, (n/3 - E)/sd, (n*2/9)**.5/sd))
def chi(f):
    x = [math.exp(f(c_)) for c_ in cells]; wt = [1/c_[4]**2 for c_ in cells]; y = [c_[3] for c_ in cells]
    A = sum(wi*xi*yi for wi, xi, yi in zip(wt, x, y))/sum(wi*xi*xi for wi, xi in zip(wt, x))
    return sum(wi*(yi - A*xi)**2 for wi, xi, yi in zip(wt, x, y)), A
C2 = lambda a, b: chi(lambda c_: a*c_[1] + b*c_[2])[0]
best = min((C2(a/4, b/4), a/4, b/4) for a in range(-8, 41) for b in range(-8, 41)); c0, a, b = best
for st in (1/20, 1/100, 1/500):
    for _ in range(4): c0, a, b = min((C2(a + i*st, b + j*st), a + i*st, b + j*st) for i in range(-6, 7) for j in range(-6, 7))
h = 0.05
fxx = (C2(a+h, b) - 2*c0 + C2(a-h, b))/h**2/2; fyy = (C2(a, b+h) - 2*c0 + C2(a, b-h))/h**2/2
fxy = (C2(a+h, b+h) - C2(a+h, b-h) - C2(a-h, b+h) + C2(a-h, b-h))/(4*h*h)/2
det = fxx*fyy - fxy*fxy; vaa, vbb, vab = fyy/det, fxx/det, -fxy/det
g = [i/400 for i in range(-400, 1601)]; ch = [chi(lambda c_, bb=bb: bb*c_[0])[0] for bb in g]; i0 = min(range(len(g)), key=ch.__getitem__)
print(f'{len(cells)} cells; one-parameter: beta {g[i0]:.3f}, chi2 {ch[i0]:.1f}; two-parameter: a {a:.3f} +- {vaa**.5:.3f}, b {b:.3f} +- {vbb**.5:.3f}, chi2 {c0:.1f}')
se = (vaa + 4*vbb - 4*vab)**.5
print(f'a - 2b = {a-2*b:+.3f} +- {se:.3f} ({(a-2*b)/se:+.2f} SE); Taniguchi-Thorne shape predicts 0')
# Phase 182: three-factor fit c = A exp(a U + b V + w W), W = L - 2U - V (the 1/p factors of r(p)).
# Taniguchi-Thorne with one exponent predicts a - 2b = 0 and w - b = 0. SEs from the numerical chi2 Hessian.
C3 = lambda p: chi(lambda c_: p[0]*c_[1] + p[1]*c_[2] + p[2]*(c_[0] - 2*c_[1] - c_[2]))[0]
P = [2*g[i0], g[i0], g[i0]]; f0 = C3(P)
for st in (0.2, 0.05, 0.01, 0.002):
    for _ in range(6):
        cand = min(((C3([P[0]+i*st, P[1]+j*st, P[2]+k*st]), [P[0]+i*st, P[1]+j*st, P[2]+k*st]) for i in (-1, 0, 1) for j in (-1, 0, 1) for k in (-1, 0, 1)), key=lambda t: t[0])
        if cand[0] >= f0: break
        f0, P = cand
h = 0.05; Hm = [[0.0]*3 for _ in range(3)]
for i in range(3):
    for j in range(3):
        def sh(di, dj):
            q = P[:]; q[i] += di; q[j] += dj; return C3(q)
        Hm[i][j] = (sh(h, h) - sh(h, -h) - sh(-h, h) + sh(-h, -h))/(4*h*h)/2
# invert the 3x3
import itertools
M = [row[:] + [float(i == j) for j in range(3)] for i, row in enumerate(Hm)]
for i in range(3):
    p = max(range(i, 3), key=lambda r: abs(M[r][i])); M[i], M[p] = M[p], M[i]; pv = M[i][i]; M[i] = [x/pv for x in M[i]]
    for r in range(3):
        if r != i: fr = M[r][i]; M[r] = [x - fr*y for x, y in zip(M[r], M[i])]
Vc = [row[3:] for row in M]
def lin(cv):
    v = sum(cv[i]*P[i] for i in range(3)); s = sum(cv[i]*cv[j]*Vc[i][j] for i in range(3) for j in range(3))**.5; return v, s
d1, s1 = lin([1, -2, 0]); d2, s2 = lin([0, -1, 1])
print(f'three-factor: a {P[0]:.3f}, b {P[1]:.3f}, w {P[2]:.3f}, chi2 {f0:.1f} (one-parameter {ch[i0]:.1f})')
print(f'a - 2b = {d1:+.3f} +- {s1:.3f} ({d1/s1:+.2f} SE); w - b = {d2:+.3f} +- {s2:.3f} ({d2/s2:+.2f} SE)')
