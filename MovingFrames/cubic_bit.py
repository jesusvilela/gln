"""Phase 113: the cube bit of z = g/conj g (z^(4B/3) = 1 in Z[i]/p) at primes
with 3 | B, by eps*p mod l and by p mod 9. Usage: cubic_bit.py lo hi a b"""
import sys
from collections import defaultdict, Counter
lo, hi, a, b = (int(x) for x in sys.argv[1:5]); l = a*a + b*b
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
byl, by9 = defaultdict(Counter), defaultdict(Counter)
for p in range(max(lo, 5), hi):
    if not sv[p] or p == l: continue
    eps = 1 if p % 4 == 1 else -1
    B = (p - eps) // 4
    if B % 3: continue
    e = 4 * B // 3
    cube = pw((a, b), e, p) == pw((a, -b % p), e, p)
    byl[(eps * p) % l][cube] += 1; by9[p % 9][cube] += 1
for name, t in (('eps p mod l', byl), ('p mod 9', by9)):
    print(name + ':', {k: (sum(t[k].values()), round(t[k][True] / sum(t[k].values()), 3)) for k in sorted(t)})
