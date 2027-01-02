"""Phase 102: for p = +-3 mod 8 (B odd) with (l/p) = 1, z = g/conj g is a
fourth power in its cyclic group of order 4B iff (eps p)^((l-1)/4) = (-1)^b
mod l, for g = a + b i. Pure Python. Usage: quartic_odd.py N"""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1000000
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
allok = True
for (a, b) in [(2,1),(2,3),(1,4),(2,5),(1,6),(4,5),(2,7),(5,6),(3,8),(5,8),(4,9),(1,10)]:
    l = a*a + b*b; n = bad = badplus = 0
    for p in range(3, N + 1):
        if not sv[p] or p == l or p % 8 not in (3, 5) or pow(l, (p - 1) // 2, p) != 1: continue
        eps = 1 if p % 4 == 1 else -1
        B = (p - eps) // 4
        four = pw((a, b), B, p) == pw((a, -b % p), B, p)
        sym = pow((eps * p) % l, (l - 1) // 4, l)
        n += 1
        bad += four != (sym == (1 if b % 2 == 0 else l - 1))
        badplus += four != (sym == 1)
    plus_fails = badplus > 0
    allok = allok and bad == 0 and plus_fails == (b % 2 == 1)
    print(f'g = {a}+{b}i (l = {l}): {n} cases; exceptions: {bad}; with sign +1 instead: {badplus}')
print('P171 and P172 hold' if allok else 'KILL')
