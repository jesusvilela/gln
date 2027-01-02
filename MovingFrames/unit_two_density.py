"""Phase 137: density of primes p with 2 | [G : <-1, u>] in Z[sqrt d], G = norm-one group mod p,
u = norm-one generator of the units of Z[sqrt d].  Usage: unit_two_density.py N"""
import sys
from math import isqrt
N = int(sys.argv[1])
sv = bytearray([1]) * (N + 1); sv[0] = sv[1] = 0
for i in range(2, isqrt(N) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
def sqfree(d): return all(d % (k*k) for k in range(2, isqrt(d) + 1))
def pell(d):                      # least x + y sqrt d with x^2 - d y^2 = +-1, by continued fractions
    a0 = isqrt(d); m, q, a = 0, 1, a0; h0, h1, k0, k1 = 1, a0, 0, 1
    while h1*h1 - d*k1*k1 not in (1, -1):
        m = a*q - m; q = (d - m*m) // q; a = (a0 + m) // q
        h0, h1 = h1, a*h1 + h0; k0, k1 = k1, a*k1 + k0
    return h1, k1, h1*h1 - d*k1*k1
def jac(x, n):
    x %= n; r = 1
    while x:
        while x % 2 == 0:
            x //= 2
            if n % 8 in (3, 5): r = -r
        x, n = n, x
        if x % 4 == 3 and n % 4 == 3: r = -r
        x %= n
    return r
for d in range(2, 51):
    if not sqfree(d): continue
    x, y, s = pell(d)
    u = (x, y) if s == 1 else (x*x + d*y*y, 2*x*y)
    def mul(a, b, M): return ((a[0]*b[0] + d*a[1]*b[1]) % M, (a[0]*b[1] + a[1]*b[0]) % M)
    def pw(a, k, M):
        r = (1, 0)
        while k:
            if k & 1: r = mul(r, a, M)
            a = mul(a, a, M); k >>= 1
        return r
    hit = tot = 0
    for p in range(3, N + 1):
        if not sv[p] or d % p == 0: continue
        n = p - jac(d, p); tot += 1
        hit += n % 4 == 0 and pw(u, n // 2, p) == (1, 0)
    D = hit / tot; se = (0.25 * 0.75 / tot) ** .5
    print(f'd = {d:2d}: eps = {x}+{y}sqrt{d} (norm {s:+d}); density {D:.4f} ({(D-0.25)/se:+.2f} SE)', flush=True)
