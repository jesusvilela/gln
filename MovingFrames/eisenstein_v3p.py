"""Phase 157: for primes (omega = 1 lines of eisenstein_h3b output), fit c(v3) = alpha + gamma min(v3, 2)
by WLS, with standard errors. Usage: eisenstein_v3p.py FILE [FILE ...]"""
import sys
from collections import defaultdict
A = defaultdict(lambda: [0, 0, 0.0])
for f in sys.argv[1:]:
    for line in open(f):
        t = line.split()
        if len(t) != 4 or not t[0].isdigit() or t[3] != '1': continue
        d, e, h = int(t[0]), int(t[1]), int(t[2]); v = 0
        while h % 3 == 0: h //= 3; v += 1
        a = A[min(v, 2)]; a[0] += 1; a[1] += e; a[2] += d ** (-1/6)
rows = []
for v in sorted(A):
    n, e, s = A[v]; c = (n/3 - e)/s; se = (n*0.3*0.7)**.5/s; rows.append((v, c, 1/se**2))
    print(f'v3 {v}{"+" if v == 2 else ""}: {n} primes, {e} Eisenstein, share {e/n:.4f}, c = {c:.3f} +- {se:.3f}')
S0 = sum(w for _, _, w in rows); S1 = sum(w*v for v, _, w in rows); S2 = sum(w*v*v for v, _, w in rows)
T0 = sum(w*c for _, c, w in rows); T1 = sum(w*v*c for v, c, w in rows); D = S0*S2 - S1*S1
g = (S0*T1 - S1*T0)/D; a = (S2*T0 - S1*T1)/D
print(f'alpha = {a:.4f} +- {(S2/D)**.5:.4f}, gamma = {g:.4f} +- {(S0/D)**.5:.4f}')
