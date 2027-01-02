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
