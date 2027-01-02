"""Exact control for Phase 21, with no external packages.

For M prime to 5, r(M) is the least s > 0 with (2-i)^s = e (2+i)^s
modulo M for a unit e in {1, -1, i, -i}. This is the collision depth of the
ray labels. Phase 21 proves r(M) > B whenever 4 * 5^B < M^2.
"""
from math import gcd

def mul(x, y, m):
    a, b = x
    c, d = y
    return ((a*c - b*d) % m, (a*d + b*c) % m)

def depth(m):
    units = [(1, 0), (m-1, 0), (0, 1), (0, m-1)]
    u, w = (1, 0), (1, 0)
    for s in range(1, 4*m*m + 2):
        u, w = mul(u, (2, 1), m), mul(w, (2, m-1), m)
        if any(mul(e, u, m) == w for e in units):
            return s
    raise ArithmeticError('no collision found below the group order bound')

def bound(m):
    """Largest B with 4 * 5^B < m^2, or -1 if there is none."""
    b = -1
    while 4 * 5**(b+1) < m*m:
        b += 1
    return b

rows, worst = [], None
for m in range(2, 401):
    if gcd(m, 5) != 1:
        continue
    r, b = depth(m), bound(m)
    if r <= b:
        raise ArithmeticError(f'bound violated at M={m}: r={r}, B={b}')
    rows.append((m, r, b))
    slack = r - (b + 1)
    if worst is None or slack < worst[1]:
        worst = ((m, r, b), slack)
print(f'{len(rows)} moduli prime to 5 in [2, 400]: r(M) > B(M) every time.')
print('tightest cases (M, r, B):', [x for x in rows if x[1] == x[2] + 1][:8])
print('largest depths (M, r, B):', sorted(rows, key=lambda x: -x[1])[:5])
for m in (2, 3, 4, 7, 13, 31, 101):
    r, b = depth(m), bound(m)
    print(f'M={m}: r={r}, proved lower bound B+1={b+1}')
