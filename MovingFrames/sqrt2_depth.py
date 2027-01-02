"""Phase 126: Z[sqrt-2]. Maximal depth of z = conj(g)/g in G/{+-1}, and the cube
bit by p mod 3l.  Usage: sqrt2_depth.py N a b [a b ...]"""
import sys
from array import array
from collections import defaultdict, Counter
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
    return ((a*c - 2*b*d) % M, (a*d + b*c) % M)
def pw(x, k, M):
    r = (1, 0)
    while k:
        if k & 1: r = mul(r, x, M)
        x = mul(x, x, M); k >>= 1
    return r
pred = {3: 0.598329, 11: 0.562649, 17: 0.561624, 19: 0.561482, 41: 0.561048}
unent = lambda l: 0.560934 if l != 3 else None
for a, b in G:
    l = a*a + 2*b*b; gb = (a, -b)
    tot = hit = 0; cube = defaultdict(Counter)
    for p in range(5, N + 1):
        if spf[p] != p or p == l: continue
        eps = 1 if p % 8 in (1, 3) else -1; n = p - eps
        ok = True
        for q in primes_of(n // 2):
            k = n // (2 * q); u = pw(gb, k, p); v = pw((a, b), k, p)
            if u == v or u == ((-v[0]) % p, (-v[1]) % p): ok = False; break
        tot += 1; hit += ok
        if n % 3 == 0 and l != 3:
            cube[p % (3 * l)][pw(gb, n // 3, p) == pw((a, b), n // 3, p)] += 1
    D = hit / tot; m = pred[l]; se = (m * (1 - m) / tot) ** .5
    print(f'g = {a}+{b}s, l = {l}: {tot} primes, maximal {D:.6f}; model {m} ({(D-m)/se:+.2f} SE)', flush=True)
    if cube:
        r = [cube[c][True] / sum(cube[c].values()) for c in cube]
        print(f'   cube rate over {len(r)} classes of p mod {3*l}: min {min(r):.3f}, max {max(r):.3f}', flush=True)
