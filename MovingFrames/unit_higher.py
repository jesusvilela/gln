"""Phase 139: cube share of u given 3 | n, and fourth-power share given 4 | n and u square, for the
norm-one unit generator u of Z[sqrt d].  Usage: unit_higher.py N [DLO DHI]"""
import sys
exec(open(__file__.replace('unit_higher.py', 'unit_two_density.py')).read().split("for d in range(2, 51):")[0])
DLO, DHI = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (2, 50)   # phase 140
for d in range(DLO, DHI + 1):
    if not sqfree(d): continue
    x, y, s = pell(d)
    u = (x, y) if s == 1 else (x*x + d*y*y, 2*x*y); t = 2 * u[0]
    def mul(a, b, M): return ((a[0]*b[0] + d*a[1]*b[1]) % M, (a[0]*b[1] + a[1]*b[0]) % M)
    def pw(a, k, M):
        r = (1, 0)
        while k:
            if k & 1: r = mul(r, a, M)
            a = mul(a, a, M); k >>= 1
        return r
    c3 = h3 = c4 = h4 = 0
    for p in range(5, N + 1):
        if not sv[p] or (d * (2 + t)) % p == 0: continue
        n = p - jac(d, p)
        if n % 3 == 0:
            c3 += 1; h3 += pw(u, n // 3, p) == (1, 0)
        if n % 4 == 0 and pw(u, n // 2, p) == (1, 0):
            c4 += 1; h4 += pw(u, n // 4, p) == (1, 0)
    r3 = h3 / c3; s3 = (2 / 9 / c3) ** .5; r4 = h4 / c4; s4 = (0.25 / c4) ** .5
    print(f'd = {d:2d}: cube {r3:.4f} ({(r3-1/3)/s3:+.2f} SE, {c3}); fourth {r4:.4f} ({(r4-0.5)/s4:+.2f} SE, {c4})', flush=True)
