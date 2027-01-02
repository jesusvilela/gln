"""Phase 155: joint model for the Eisenstein share, share = 1/3 - c d^(-1/6) with
c = alpha + beta (omega - 1) + gamma min(v3, 2), v3 = v3(h(-3d)). `fit FILES` fits alpha, beta, gamma
(and the omega-only and v3-only submodels) by weighted least squares on cell coefficients;
`test A B G FILES` scores fresh data per (omega, min(v3,2)) cell against given coefficients (chi^2)."""
import sys
from collections import defaultdict
def cells(files):
    A = defaultdict(lambda: [0, 0, 0.0])
    for f in files:
        for line in open(f):
            t = line.split()
            if len(t) != 4 or not t[0].isdigit(): continue
            d, e, h, w = map(int, t); v = 0
            while h % 3 == 0: h //= 3; v += 1
            a = A[(min(w, 5), min(v, 2))]; a[0] += 1; a[1] += e; a[2] += d ** (-1/6)
    return A
mode = sys.argv[1]
if mode == 'fit':
    A = cells(sys.argv[2:]); rows = []
    for (w, v), (n, e, s) in A.items():
        if n < 300: continue
        c = (n/3 - e)/s; se = (n*0.3*0.7)**.5/s; rows.append((w, v, c, 1/se**2))
    import itertools
    def wls(cols):
        k = len(cols); M = [[0.0]*k for _ in range(k)]; y = [0.0]*k
        for w, v, c, wt in rows:
            x = [f(w, v) for f in cols]
            for i in range(k):
                y[i] += wt*x[i]*c
                for j in range(k): M[i][j] += wt*x[i]*x[j]
        # solve
        for i in range(k):
            p = M[i][i]
            for j in range(i+1, k):
                r = M[j][i]/p
                for l in range(k): M[j][l] -= r*M[i][l]
                y[j] -= r*y[i]
        b = [0.0]*k
        for i in reversed(range(k)): b[i] = (y[i] - sum(M[i][j]*b[j] for j in range(i+1, k)))/M[i][i]
        chi = sum(wt*(c - sum(bb*f(w, v) for bb, f in zip(b, cols)))**2 for w, v, c, wt in rows)
        return b, chi
    one = lambda w, v: 1.0; om = lambda w, v: w - 1; v3 = lambda w, v: v
    for name, cols in (('joint', [one, om, v3]), ('omega only', [one, om]), ('v3 only', [one, v3])):
        b, chi = wls(cols); print(f'{name}: coefficients {[round(x, 4) for x in b]}, chi2 {chi:.1f} on {len(rows) - len(cols)} df')
else:
    a, b, g = map(float, sys.argv[2:5]); A = cells(sys.argv[5:]); chi = 0; k = 0
    for (w, v), (n, e, s) in sorted(A.items()):
        if n < 300: continue
        c = a + b*(w - 1) + g*v; pr = n/3 - c*s; p = pr/n; z = (e - pr)/(n*p*(1-p))**.5; chi += z*z; k += 1
        print(f'omega {w}, v3 {v}{"+" if v == 2 else ""}: {n} d, {e} Eisenstein, predicted {pr:.1f} ({z:+.2f} SE)')
    print(f'chi2 {chi:.2f} on {k} cells')
