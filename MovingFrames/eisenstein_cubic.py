"""Phase 123: in Z[omega] (omega^2 = -1 - omega), the cube bit and the
fourth-power bit of z = conj g / g modulo p, by eps*p mod l.
Usage: eisenstein_cubic.py N"""
import sys
from collections import defaultdict, Counter
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
sv = bytearray([1]) * (N + 1); sv[0] = sv[1] = 0
for i in range(2, int(N ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
def mul(x, y, m):
    a, b = x; c, d = y
    return ((a*c - b*d) % m, (a*d + b*c - b*d) % m)
def pw(x, n, m):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x, m)
        x = mul(x, x, m); n >>= 1
    return r
def conj(x, m): a, b = x; return ((a - b) % m, (-b) % m)
def power_bit(g, k, p):     # z^k = 1  iff  conj(g)^k = g^k  mod p
    return pw(conj(g, p), k, p) == pw(g, k, p)
allok = True
for (a, b) in [(3, 1), (4, 1), (5, 2), (6, 1), (7, 3)]:
    l = a*a - a*b + b*b; cubes = {pow(x, 3, l) for x in range(1, l)}; q4 = {pow(x, 4, l) for x in range(1, l)}
    bad = n9 = 0; t3 = defaultdict(Counter); t4 = defaultdict(Counter)
    for p in range(5, N + 1):
        if not sv[p] or p == l: continue
        eps = 1 if p % 3 == 1 else -1
        n = p - eps; c = (eps * p) % l
        cube = power_bit((a, b), n // 3, p)
        if n % 9 == 0:
            n9 += 1; bad += cube != (c in cubes)
        else:
            t3[c][cube] += 1
        if n % 8 == 0 and power_bit((a, b), n // 2, p):
            t4[c][power_bit((a, b), n // 4, p)] += 1
    rate = lambda t: {k: round(t[k][True] / sum(t[k].values()), 3) for k in sorted(t)}
    allok = allok and bad == 0
    print(f'g = {a}+{b}w (l = {l}): 9 | p - eps: {n9} primes, P198 exceptions {bad}')
    print('   cube rate when 3 || p - eps, by eps p mod l:', rate(t3))
    print('   fourth-power rate (8 | p - eps, z square), by eps p mod l:', rate(t4))
print('P198 holds' if allok else 'P198 KILLED')
