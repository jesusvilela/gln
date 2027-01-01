"""Phase 63 control. Exact collision depth r(M) (same definition as
ray_control.py) for the family M_j = 2 max(|Re|, |Im|) of (2+i)^j, j <= 12,
and a census of every modulus up to 2000 where the Phase 21 bound is tight.
No external packages."""
from math import gcd
def mul(x, y, m): a, b = x; c, d = y; return ((a*c - b*d) % m, (a*d + b*c) % m)
def depth(m, cap):
    units = [(1, 0), (m-1, 0), (0, 1), (0, m-1)]; u = w = (1, 0)
    for s in range(1, cap + 1):
        u, w = mul(u, (2, 1), m), mul(w, (2, m-1), m)
        if any(mul(e, u, m) == w for e in units): return s
    return None
def bound(m):
    b = -1
    while 4 * 5**(b+1) < m*m: b += 1
    return b
z, fam = (1, 0), []
for j in range(1, 13):
    z = (z[0]*2 - z[1], z[0] + 2*z[1])
    M = 2 * max(abs(z[0]), abs(z[1]))
    r, b = depth(M, j + 1), bound(M)
    assert gcd(M, 5) == 1 and b == j - 1 and r == j, (j, M, r, b)
    fam.append(M)
print('M_j for j = 1..12:', fam, '— each has r(M_j) = j = B + 1')
tight, total = [], 0
for m in range(2, 2001):
    if gcd(m, 5) != 1: continue
    total += 1
    b = bound(m)
    if depth(m, b + 1) == b + 1: tight.append(m)
inf = [m for m in tight if m in fam]
print(f'moduli prime to 5 in [2, 2000]: {total}; tight: {len(tight)} ({100*len(tight)/total:.1f}%)')
print('tight moduli:', tight)
print('of these in the family:', inf)
