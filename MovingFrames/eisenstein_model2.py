"""Phase 126: a-priori maximal-depth model in Z[sqrt-2] (units +-1):
obstruction at 2 iff 4 | n and (l/p) = 1, at l with probability 1/l, Artin at q >= 3."""
from math import gcd
N = 10**7
sv = bytearray([1]) * N; sv[0] = sv[1] = 0
for i in range(2, int(N ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
art = lambda q: 1 - 1 / (q * (q - 1))
def jac(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0
se = (0.6 * 0.4 / 1270000) ** .5
for l in (3, 11, 17, 19, 41):
    F = 1.0
    for q in range(3, N):
        if sv[q] and q != l: F *= art(q)
    M = 8 * l; t = c = 0
    for p in range(1, M):
        if gcd(p, M) != 1: continue
        e = 1 if p % 8 in (1, 3) else -1; n = p - e
        t += (not (n % 4 == 0 and jac(l, p) == 1)) * (1 - (1 / l if n % l == 0 else 0)); c += 1
    m = F * t / c; nv = F * 0.75 * art(l)
    print(l, "entangled", round(m, 6), "unentangled", round(nv, 6), "gap/SE", round((m - nv) / se, 1), flush=True)
