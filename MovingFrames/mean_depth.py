"""Phases 111-112: the mean of r(p)/B over primes p in [LO, N) for g = a + b i,
against the Stephens-type prediction: phase 111 (independent factors, killed
for l = 5) and phase 112 (l-divisibility entangled with the quartic bit).
Usage: mean_depth.py [LO:]N a b"""
import sys, math
from array import array
LO, N = (int(x) for x in sys.argv[1].split(':')) if ':' in sys.argv[1] else (3, int(sys.argv[1]))
a, b = int(sys.argv[2]), int(sys.argv[3]); l = a*a + b*b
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
pred = C * (0.5 * (1 - f) + 0.25 + 0.25 * (1 - 2 * f) * 3 / 7)          # phase 111
def L_mean(l):        # E[l-part of r/B | l | B]
    return sum((1 - 1/l) * l**-(e-1) * sum((l**-t * (1 - 1/l) if t < e else l**-e) * l**-t for t in range(e + 1))
               for e in range(1, 60))
def E2p(v):           # 2-part of r/B when z is a fourth power (s >= 2), random higher bits
    return sum((2.0**-(j-1) if j < v else 2.0**-(v-2)) * 2.0**-min(j, v-2) for j in range(2, v + 1))
pi4 = ((l - 1) / 4 - 1) / ((l - 1) / 2 - 1); Lm = L_mean(l)
X = sum(2.0**-(v-2) * ((2/(l-1)) * E2p(v) * Lm + (1 - 2/(l-1)) * (pi4 * E2p(v) + (1 - pi4) * 0.5))
        for v in range(3, 80))
pred2 = C * (0.5 * (1 - f) + 0.5 * (0.5 + 0.5 * X))                          # phase 112
n = 0; s1 = s2 = 0.0
for p in range(max(LO, 3), N + 1):
    if not sv[p] or p == l: continue
    B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
    r, m = B, B
    while m > 1:
        q = spf[m]
        while m % q == 0: m //= q
        while r % q == 0 and coll(r // q, p): r //= q
    x = r / B; n += 1; s1 += x; s2 += x * x
mean = s1 / n; sd = math.sqrt(s2 / n - mean * mean); se = sd / math.sqrt(n)
print(f'l = {l}, [{LO}, {N}): {n} primes, mean r/B = {mean:.6f} (SE {se:.6f}); '
      f'phase 111 {pred:.6f} ({(mean - pred) / se:+.2f} SE); phase 112 {pred2:.6f} ({(mean - pred2) / se:+.2f} SE)')
