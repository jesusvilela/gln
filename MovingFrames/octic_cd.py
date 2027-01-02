"""Phase 104: the eighth-power bit of z = (2+i)/(2-i) at split p with 8 | B
and z a fourth power, against p = c^2 + d^2 (c odd, d even).
Usage: octic_cd.py lo hi"""
import sys, math
from collections import defaultdict, Counter
lo, hi = int(sys.argv[1]), int(sys.argv[2])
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
def coll(j, p):
    u, w = pw((2, 1), j, p), pw((2, p - 1), j, p)
    return any(mul(e, u, p) == w for e in [(1, 0), (p-1, 0), (0, 1), (0, p-1)])
def two_squares(p):
    x = next(pow(c, (p - 1) // 4, p) for c in range(2, p) if pow(c, (p - 1) // 2, p) == p - 1)
    a, b = p, x
    while b * b > p: a, b = b, a % b
    c, d = b, math.isqrt(p - b * b)
    return (c, d) if c % 2 else (d, c)
tab = defaultdict(Counter)
for p in range(max(lo, 3), hi):
    if not sv[p] or p % 32 != 1 or p % 5 != 1: continue      # split, 8 | B, z a fourth power (p = 1 mod 80)
    B = (p - 1) // 4
    c, d = two_squares(p)
    tab[(c % 5 if c % 5 <= 2 else 5 - c % 5, d % 5 if d % 5 <= 2 else 5 - d % 5, d % 16)][coll(B // 8, p)] += 1
for k in sorted(tab):
    n = sum(tab[k].values()); print(k, n, round(tab[k][True] / n, 3))
