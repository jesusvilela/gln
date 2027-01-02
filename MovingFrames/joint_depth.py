"""Phase 119: proportion of primes at which the depth is maximal for two
Gaussian primes at once (default 2+i and 2+3i), against the joint Artin-type
model D = F/2 + F/(8 f(l1) f(l2)). Usage: joint_depth.py N [a1 b1 a2 b2]"""
import sys, math
from array import array
N = int(sys.argv[1])
a1, b1, a2, b2 = (int(x) for x in sys.argv[2:6]) if len(sys.argv) > 5 else (2, 1, 2, 3)
l1, l2 = a1*a1 + b1*b1, a2*a2 + b2*b2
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
def coll(a, b, j, p):
    u, w = pw((a, b), j, p), pw((a, -b % p), j, p)
    return any(mul(e, u, p) == w for e in [(1, 0), (p-1, 0), (0, 1), (0, p-1)])
f = lambda q: 1 - (2*q - 1) / (q * q * (q - 1))
F = 1.0
for q in range(3, N + 1):
    if sv[q]: F *= f(q)
D = F / 2 + F / (8 * f(l1) * f(l2))
A = 0.3739558136
C = lambda l: A * (1 + l * (l - 1) / (2 * (l * l - l - 1)))
n = hit = 0
for p in range(3, N + 1):
    if not sv[p] or p in (l1, l2): continue
    B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
    qs = []; m = B
    while m > 1:
        q = spf[m]; qs.append(q)
        while m % q == 0: m //= q
    full = all(not coll(a1, b1, B // q, p) for q in qs) and all(not coll(a2, b2, B // q, p) for q in qs)
    n += 1; hit += full
obs = hit / n; se = math.sqrt(D * (1 - D) / n)
print(f'l = {l1}, {l2}: {n} primes, both maximal in {hit} = {obs:.5f}; model {D:.5f} ({(obs - D) / se:+.2f} SE); '
      f'independence {C(l1) * C(l2):.5f} ({(obs - C(l1) * C(l2)) / se:+.1f} SE)')
