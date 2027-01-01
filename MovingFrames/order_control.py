"""Phase 66 control: collision at depth j iff r(M) | j, for M <= 600 prime
to 5 and 1 <= j <= 3 r(M). Direct iteration; no external packages."""
from math import gcd
def mul(x, y, m): a, b = x; c, d = y; return ((a*c - b*d) % m, (a*d + b*c) % m)
checked = 0
for m in range(2, 601):
    if gcd(m, 5) != 1: continue
    units = [(1 % m, 0), ((m-1) % m, 0), (0, 1 % m), (0, (m-1) % m)]
    u = w = (1 % m, 0); hits = []
    for j in range(1, 4 * m * m + 2):
        u, w = mul(u, (2, 1), m), mul(w, (2, m-1), m)
        if any(mul(e, u, m) == w for e in units):
            hits.append(j)
            if len(hits) == 1: r = j
            if j >= 3 * r: break
    assert hits == list(range(r, 3 * r + 1, r)), (m, r, hits)
    checked += 1
print(f'{checked} moduli: collision depths up to 3 r(M) are exactly the multiples of r(M).')
