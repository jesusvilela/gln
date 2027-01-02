"""Phase 77 control: for split primes l = a^2 + b^2 (l = 1 mod 4), the square
law (2 | B => r_l(p) | B/2 iff (l/p) = 1) and the density of primes with
r_l(p) = B against C_l = A (1 + l(l-1) / (2(l^2 - l - 1))). Pure Python."""
import sys, math
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
A = 0.3739558136192
sv = bytearray([1]) * (N + 1); sv[0] = sv[1] = 0
for i in range(2, int(N ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
def mul(x, y, m): a, b = x; c, d = y; return ((a*c - b*d) % m, (a*d + b*c) % m)
def pw(x, n, m):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x, m)
        x = mul(x, x, m); n >>= 1
    return r
def pf(n):
    f, q = [], 2
    while q * q <= n:
        if n % q == 0:
            f.append(q)
            while n % q == 0: n //= q
        q += 1
    if n > 1: f.append(n)
    return f
def legendre(a, p): return pow(a % p, (p - 1) // 2, p) == 1
ok = True
LS = tuple(int(x) for x in sys.argv[2].split(',')) if len(sys.argv) > 2 else (5, 13, 17, 29, 37)
for l in LS:
    a = next(x for x in range(1, l) if int(math.isqrt(l - x*x)) ** 2 == l - x*x); b = math.isqrt(l - a*a)
    g, gb = (a, b), (a, -b)
    def coll(j, m):
        u, w = pw((g[0] % m, g[1] % m), j, m), pw((gb[0] % m, gb[1] % m), j, m)
        return any(mul(e, u, m) == w for e in [(1, 0), (m-1, 0), (0, 1), (0, m-1)])
    att = n = sq = 0
    for p in range(3, N + 1):
        if not sv[p] or p == l: continue
        B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
        assert coll(B, p), (l, p)                      # r_l(p) | B
        qs = pf(B)
        if B % 2 == 0 and p < 10**6:
            assert coll(B // 2, p) == legendre(l, p), (l, p); sq += 1
        att += all(not coll(B // q, p) for q in qs); n += 1
    C = A * (1 + l * (l - 1) / (2 * (l * l - l - 1)))
    gap = (att / n - C) / C
    ok = ok and abs(gap) < 0.005
    print(f'l = {l} = {a}^2+{b}^2: square law held at {sq} primes < 10^6; '
          f'proportion {att/n:.6f} over {n} primes, C_l = {C:.6f}, gap {100*gap:+.3f}%')
if N >= 2000000: print('all gaps below 0.5%' if ok else 'KILL: a gap of 0.5% or more')
else: print('square law checked; density not judged below N = 2e6 (sampling error ~0.7%)')
