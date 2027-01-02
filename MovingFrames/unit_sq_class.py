"""Phase 138: exact check of u^(n/2) = ((2 + tr u)/p) for the norm-one generator u of Z[sqrt d].
Usage: unit_sq_class.py N"""
import sys
from math import isqrt
exec(open(__file__.replace('unit_sq_class.py', 'unit_two_density.py')).read().split("for d in range(2, 51):")[0].replace("N = int(sys.argv[1])", "N = int(sys.argv[1])"))
bad = tot = 0
for d in range(2, 51):
    if not sqfree(d): continue
    x, y, s = pell(d)
    u = (x, y) if s == 1 else (x*x + d*y*y, 2*x*y)
    t = 2 * u[0]
    def mul(a, b, M): return ((a[0]*b[0] + d*a[1]*b[1]) % M, (a[0]*b[1] + a[1]*b[0]) % M)
    def pw(a, k, M):
        r = (1, 0)
        while k:
            if k & 1: r = mul(r, a, M)
            a = mul(a, a, M); k >>= 1
        return r
    for p in range(3, N + 1):
        if not sv[p] or (2 * d * (2 + t)) % p == 0: continue
        n = p - jac(d, p); v = pw(u, n // 2, p); L = jac(2 + t, p)
        tot += 1; bad += v != ((1, 0) if L == 1 else (p - 1, 0))
print(f'{tot} (d, p) cases, {bad} exceptions')
