"""Phase 178: is the per-factor exponent the same for small and large primes? Input lines
d ebit omega L Ls (eisenstein_ram.c with T). Ll = L - Ls. Cells: omega (2..5, capped) x quintile of Ls x tercile of Ll,
cut points within omega from the L parts alone; c and SE as in eisenstein_ram.py. Fit c = A exp(bs Ls + bl Ll)
by weighted least squares on a grid (A analytic); report the Delta chi2 = 1 ranges and bs - bl with SE from
the local curvature of chi2."""
import sys, math
from collections import defaultdict
byw = defaultdict(list)
for f in sys.argv[1:]:
    for line in open(f):
        d, e, w, L, Ls = line.split(); w = min(int(w), 5)
        if w >= 2: byw[w].append((int(d), int(e), float(Ls), float(L) - float(Ls)))
cells = []
for w, rs in sorted(byw.items()):
    a = sorted(r[2] for r in rs); b = sorted(r[3] for r in rs)
    ca = [a[len(a)*q//5] for q in range(1, 5)]; cb = [b[len(b)*q//3] for q in range(1, 3)]
    acc = defaultdict(lambda: [0, 0, 0.0, 0.0, 0.0])
    for d, e, s, l in rs:
        k = (sum(s >= c for c in ca), sum(l >= c for c in cb)); t = acc[k]
        t[0] += 1; t[1] += e; t[2] += d ** (-1/6); t[3] += s; t[4] += l
    for k, (n, E, sd, S, Lg) in sorted(acc.items()):
        if n >= 300: cells.append((S/n, Lg/n, (n/3 - E)/sd, (n*2/9)**.5/sd))
def chi(bs, bl):
    x = [math.exp(bs*s + bl*l) for s, l, _, _ in cells]; wt = [1/se**2 for *_, se in cells]; y = [c for _, _, c, _ in cells]
    A = sum(wi*xi*yi for wi, xi, yi in zip(wt, x, y))/sum(wi*xi*xi for wi, xi in zip(wt, x))
    return sum(wi*(yi - A*xi)**2 for wi, xi, yi in zip(wt, x, y)), A
best = min(((chi(bs/20, bl/20)[0], bs/20, bl/20) for bs in range(-40, 101) for bl in range(-80, 161)))
c0, bs, bl = best
for _ in range(3):
    best = min(((chi(bs + i/200, bl + j/200)[0], bs + i/200, bl + j/200) for i in range(-10, 11) for j in range(-10, 11))); c0, bs, bl = best
h = 0.02
def H(f, x, y):
    fxx = (f(x+h, y) - 2*f(x, y) + f(x-h, y))/h**2; fyy = (f(x, y+h) - 2*f(x, y) + f(x, y-h))/h**2
    fxy = (f(x+h, y+h) - f(x+h, y-h) - f(x-h, y+h) + f(x-h, y-h))/(4*h*h); return fxx/2, fyy/2, fxy/2
a, b, cxy = H(lambda x, y: chi(x, y)[0], bs, bl); det = a*b - cxy*cxy
vss, vll, vsl = b/det, a/det, -cxy/det
dse = (vss + vll - 2*vsl)**.5
print(f'{len(cells)} cells; beta_small = {bs:.3f} +- {vss**.5:.3f}, beta_large = {bl:.3f} +- {vll**.5:.3f}, A = {chi(bs, bl)[1]:.4f}, chi2 {c0:.1f} on {len(cells)-3} df')
print(f'beta_small - beta_large = {bs-bl:+.3f} +- {dse:.3f} ({(bs-bl)/dse:+.2f} SE)')
