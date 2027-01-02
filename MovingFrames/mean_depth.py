"""Phase 111: the mean of r(p)/B over primes p < N for g = a + b i, against the
Stephens-type prediction C'_l * [1/2 (1 - f) + 1/4 + 1/4 (1 - 2f) 3/7],
f = l/(l^3 - 1). Usage: mean_depth.py N a b"""
import sys, math
from array import array
N, a, b = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); l = a*a + b*b
sv = bytearray([1]) * (N + 2); sv[0] = sv[1] = 0
for i in range(2, int((N + 1) ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
M = N // 4 + 2
spf = array('i', range(M))
for i in range(2, int(M ** .5) + 1):
    if spf[i] == i:
        for j in range(i*i, M, i):
            if spf[j] == j: spf[j] = i
def mul(x, y, m): u, v = x; c, d = y; return ((u*c - v*d) % m, (u*d + v*c) % m)
def pw(x, n, m):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x, m)
        x = mul(x, x, m); n >>= 1
    return r
def coll(j, p):
    u, w = pw((a, b), j, p), pw((a, -b % p), j, p)
    return any(mul(e, u, p) == w for e in [(1, 0), (p-1, 0), (0, 1), (0, p-1)])
C = 1.0
for q in range(3, N + 1):
    if sv[q] and q != l: C *= 1 - q / (q**3 - 1)
f = l / (l**3 - 1)
pred = C * (0.5 * (1 - f) + 0.25 + 0.25 * (1 - 2 * f) * 3 / 7)
n = 0; s1 = s2 = 0.0
for p in range(3, N + 1):
    if not sv[p] or p == l: continue
    B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
    r, m = B, B
    while m > 1:
        q = spf[m]
        while m % q == 0: m //= q
        while r % q == 0 and coll(r // q, p): r //= q
    x = r / B; n += 1; s1 += x; s2 += x * x
mean = s1 / n; sd = math.sqrt(s2 / n - mean * mean); se = sd / math.sqrt(n)
print(f'l = {l}: {n} primes, mean r/B = {mean:.6f} (SE {se:.6f}); predicted {pred:.6f}; '
      f'deviation {(mean - pred) / se:+.2f} SE')
