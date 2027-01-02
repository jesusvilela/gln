"""Phase 125: proportion of primes at which z = conj(g)/g generates G/mu6 in Z[omega]/p.
Usage: eisenstein_depth.py N a b [a b ...]"""
import sys
from array import array
N = int(sys.argv[1]); G = [(int(sys.argv[i]), int(sys.argv[i+1])) for i in range(2, len(sys.argv), 2)]
spf = array('I', [0]) * (N + 2)
for i in range(2, N + 2):
    if spf[i] == 0:
        for j in range(i, N + 2, i):
            if spf[j] == 0: spf[j] = i
def primes_of(m):
    s = set()
    while m > 1: q = spf[m]; s.add(q); m //= q
    return s
def mul(x, y, M):
    a, b = x; c, d = y
    return ((a*c - b*d) % M, (a*d + b*c - b*d) % M)
def pw(x, k, M):
    r = (1, 0)
    while k:
        if k & 1: r = mul(r, x, M)
        x = mul(x, x, M); k >>= 1
    return r
pred = {7: 0.605626, 13: 0.600259, 19: 0.599207, 37: 0.598554}
for a, b in G:
    l = a*a - a*b + b*b; gb = (a - b, -b)
    units = lambda M: [pw((1, 1), k, M) for k in range(6)]   # 1+omega = -omega^2 generates mu6
    tot = hit = 0
    for p in range(7, N + 1):
        if spf[p] != p or p == l: continue
        eps = 1 if p % 3 == 1 else -1; n = p - eps; U = units(p)
        ok = True
        for q in primes_of(n // 6):
            k = n // (6 * q); u = pw(gb, k, p); v = pw((a, b), k, p)
            if any(mul(w, v, p) == u for w in U): ok = False; break
        tot += 1; hit += ok
    D = hit / tot; m = pred.get(l); se = (m * (1 - m) / tot) ** .5
    print(f'g = {a}+{b}w, l = {l}: {tot} primes, maximal {hit} = {D:.6f}; model {m} ({(D-m)/se:+.2f} SE); unentangled 0.598329 ({(D-0.598329)/se:+.2f} SE)')
