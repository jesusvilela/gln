"""Phase 97: the Wieferich quotient v = ((g^B u - conj g^B)/p) mod pi at split
primes p, tested for uniformity on F_p. Pure Python.
Usage: quotient_uniform.py N a b [inert]
Phase 98: with "inert", p = 3 mod 4 and the coordinate of D on the line
D = -u conj(D): D.im if u = 1, else D.re."""
import sys, math
N = int(sys.argv[1]); a, b = int(sys.argv[2]), int(sys.argv[3])
INERT = len(sys.argv) > 4 and sys.argv[4] == 'inert'
zeros = []
l = a*a + b*b
sv = bytearray([1]) * (N + 1); sv[0] = sv[1] = 0
for i in range(2, int(N ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
def mul(x, y, m): u, v = x; c, d = y; return ((u*c - v*d) % m, (u*d + v*c) % m)
def pw(x, n, m):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x, m)
        x = mul(x, x, m); n >>= 1
    return r
BINS = 20; cnt = [0] * BINS; n = zero = 0
for p in range(7 if INERT else 5, N + 1, 4):
    if not sv[p] or p == l: continue
    B = (p + 1) // 4 if INERT else (p - 1) // 4; M = p * p
    x, y = pw((a, b), B, M), pw((a, -b % M), B, M)
    D = None
    for e in [(1, 0), (M-1, 0), (0, 1), (0, M-1)]:
        t = mul(x, e, M); d = ((t[0] - y[0]) % M, (t[1] - y[1]) % M)
        if d[0] % p == 0 and d[1] % p == 0: D = (d[0] // p, d[1] // p); ue = e; break
    assert D is not None, p
    if INERT:
        uu = (ue[0] % p, ue[1] % p); Dc = (D[0] % p, -D[1] % p)
        m = mul(uu, Dc, p); assert ((D[0] + m[0]) % p, (D[1] + m[1]) % p) == (0, 0), p
        v = D[1] % p if uu == (1, 0) else D[0] % p
        n += 1; zero += v == 0; cnt[v * BINS // p] += 1
        if v == 0: zeros.append(p)
        continue
    s = next(pow(c, (p - 1) // 4, p) for c in range(2, p) if pow(c, (p - 1) // 2, p) == p - 1)
    v = (D[0] + D[1] * s) % p
    n += 1; zero += v == 0; cnt[v * BINS // p] += 1
chi = sum((c - n / BINS) ** 2 / (n / BINS) for c in cnt); df = BINS - 1
x = ((chi / df) ** (1/3) - (1 - 2/(9*df))) / math.sqrt(2/(9*df))
pval = 0.5 * math.erfc(x / math.sqrt(2))
print(f'l = {l}: {n} {"inert" if INERT else "split"} primes; v = 0 at {zero}; chi2 = {chi:.1f} on {df} df, p ~ {pval:.3f}')
print(f'zeros at {zeros}' if INERT else '', end='\n' if INERT else '')
print('uniform' if pval > 0.001 else 'KILL: non-uniform quotient')
