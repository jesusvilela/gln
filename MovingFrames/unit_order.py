"""Phase 99: rho(p)/r(p) for g = a + b i, where rho is the order of z = g/conj g
in (Z[i]/p)^x and r its order modulo units. Tabulated by (p mod 16, p mod l).
Usage: unit_order.py lo hi [a b]"""
import sys, math
from collections import Counter, defaultdict
lo, hi = int(sys.argv[1]), int(sys.argv[2])
a, b = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (2, 1)
l = a*a + b*b
sv = bytearray([1]) * (hi + 1); sv[0] = sv[1] = 0
for i in range(2, int(hi ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
def mul(x, y, m): u, v = x; c, d = y; return ((u*c - v*d) % m, (u*d + v*c) % m)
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
def unit_of(j, p):
    u, w = pw((a, b), j, p), pw((a, -b % p), j, p)
    for k, e in enumerate([(1, 0), (p-1, 0), (0, 1), (0, p-1)]):
        if mul(e, u, p) == w: return k
    return None
ORD = [1, 2, 4, 4]       # orders of 1, -1, i, -i
tab = defaultdict(Counter)
for p in range(max(lo, 3), hi):
    if not sv[p] or p == l or p == 2: continue
    B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
    r = B
    for q in pf(B):
        while r % q == 0 and unit_of(r // q, p) is not None: r //= q
    tab[(p % 16, p % l)][ORD[unit_of(r, p)]] += 1
for key in sorted(tab):
    c = tab[key]; n = sum(c.values())
    print(key, n, {k: round(c[k] / n, 3) for k in (1, 2, 4)})
