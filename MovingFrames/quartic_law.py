"""Phase 90: the quartic law. For g = a + b i, l = a^2 + b^2, a prime p with
4 | B = (p -+ 1)/4 and (l/p) = 1 (z a square, section 78): is z a fourth
power (collision at B/4)? For l = 5 the observed law is: iff p = +-1 mod 80.
For other l, tabulate by (p mod 16, p mod l). Pure Python.
Usage: quartic_law.py lo hi [a b]"""
import sys, math
from collections import Counter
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
def coll(j, p):
    u, w = pw((a % p, b % p), j, p), pw((a % p, -b % p), j, p)
    return any(mul(e, u, p) == w for e in [(1, 0), (p-1, 0), (0, 1), (0, p-1)])
n, t, bad = Counter(), Counter(), 0
q4 = {pow(x, 4, l) for x in range(1, l)}
gbad = 0
for p in range(max(lo, 3), hi):
    if not sv[p] or p == l: continue
    B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
    if B % 4 or pow(l, (p - 1) // 2, p) != 1: continue
    four = coll(B // 4, p)
    key = (p % 16, p % l); n[key] += 1; t[key] += four
    if l == 5 and four != (p % 80 in (1, 79)): bad += 1
    eps = 1 if p % 4 == 1 else -1
    if four != ((eps * p) % l in q4): gbad += 1
for key in sorted(n): print(key, n[key], round(t[key] / n[key], 4))
if l == 5: print(f'exceptions to the p = +-1 mod 80 law: {bad}')
print(f'l = {l}: {sum(n.values())} primes; exceptions to the general law (eps p a fourth power mod l): {gbad}')
