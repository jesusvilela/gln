"""Phase 159: join real_classno output (d, ebit, h+(d), omega) with eisenstein_h3b output (d, ebit, h(-3d),
omega), then WLS-fit cell coefficients c on [1, omega-1, min(v3(h(-3d)),2), [3 | h+(d)]].
Usage: eisenstein_real3.py REALFILE H3FILE"""
import sys
R = {}
for line in open(sys.argv[1]):
    d, e, h, w = map(int, line.split()); R[d] = h
from collections import defaultdict
A = defaultdict(lambda: [0, 0, 0.0]); bad = 0
def v3(h):
    v = 0
    while h % 3 == 0: h //= 3; v += 1
    return v
for line in open(sys.argv[2]):
    t = line.split()
    if len(t) != 4 or not t[0].isdigit(): continue
    d, e, hi, w = map(int, t)
    if d not in R: continue
    hr = R.pop(d); vi, r = min(v3(hi), 2), int(hr % 3 == 0)
    if r and v3(hi) == 0: bad += 1                      # Scholz: 3 | h(d) implies 3 | h(-3d)
    a = A[(min(w, 5), vi, r)]; a[0] += 1; a[1] += e; a[2] += d ** (-1/6)
print(f'Scholz violations (3 | h(d), 3 does not divide h(-3d)): {bad}; unmatched real lines: {len(R)}')
rows = [(w, v, r, (n/3 - e)/s, s*s/(n*0.3*0.7), n) for (w, v, r), (n, e, s) in A.items() if n >= 300]
def inv(M):
    k = len(M); B = [row[:] + [float(i == j) for j in range(k)] for i, row in enumerate(M)]
    for i in range(k):
        p = max(range(i, k), key=lambda q: abs(B[q][i])); B[i], B[p] = B[p], B[i]
        pv = B[i][i]; B[i] = [x / pv for x in B[i]]
        for q in range(k):
            if q != i: f = B[q][i]; B[q] = [x - f * y for x, y in zip(B[q], B[i])]
    return [row[k:] for row in B]
for name, X in (('imaginary v3 only', lambda w, v, r: [1, w - 1, v]), ('with real 3 | h(d)', lambda w, v, r: [1, w - 1, v, r])):
    xs = [X(w, v, r) for w, v, r, *_ in rows]; ys = [q[3] for q in rows]; ws = [q[4] for q in rows]; k = len(xs[0])
    N = [[sum(wt * x[i] * x[j] for x, wt in zip(xs, ws)) for j in range(k)] for i in range(k)]
    C = inv(N); g = [sum(wt * x[i] * y for x, y, wt in zip(xs, ys, ws)) for i in range(k)]
    b = [sum(C[i][j] * g[j] for j in range(k)) for i in range(k)]
    chi = sum(wt * (y - sum(bb * xx for bb, xx in zip(b, x)))**2 for x, y, wt in zip(xs, ys, ws))
    print(f'{name}: ' + ', '.join(f'{x:.4f} +- {C[i][i]**.5:.4f}' for i, x in enumerate(b)) + f'; chi2 {chi:.1f} on {len(rows) - k} df')
print(f'{sum(q[5] for q in rows)} d in {len(rows)} cells')
