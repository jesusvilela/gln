"""Phase 64 control, independent of the divisibility criterion.
For each M <= 5000 prime to 5 with an admissible B (4*5^B < M^2, B maximal),
compare the ray label of (2+i)^(B+1) mod M with that of every other ideal of
norm 5^(B+1), i.e. every (2+i)^s (2-i)^t with s + t = B + 1, t >= 1, up to
the four units. Tight means some such ideal collides. Then compare with the
criterion of Phase 64: M divides 2a, 2b, a+b or a-b, where (2+i)^(B+1) = a+bi.
No external packages."""
from math import gcd
def mul(x, y, m): a, b = x; c, d = y; return ((a*c - b*d) % m, (a*d + b*c) % m)
def pw(x, n, m):
    r = (1 % m, 0)
    for _ in range(n): r = mul(r, x, m)
    return r
def bound(m):
    b = -1
    while 4 * 5**(b+1) < m*m: b += 1
    return b
def brute(m, j):
    units = [(1, 0), (m-1, 0), (0, 1), (0, m-1)]
    top = pw((2, 1), j, m)
    for t in range(1, j + 1):
        other = mul(pw((2, 1), j - t, m), pw((2, m - 1), t, m), m)
        if any(mul(e, top, m) == other for e in units): return True
    return False
def crit(m, j):
    a, b = 1, 0
    for _ in range(j): a, b = 2*a - b, a + 2*b
    return any(c % m == 0 for c in (2*a, 2*b, a + b, a - b))
tight, n = [], 0
for m in range(3, 5001):
    if gcd(m, 5) != 1: continue
    n += 1
    j = bound(m) + 1
    bt, ct = brute(m, j), crit(m, j)
    assert bt == ct, (m, j, bt, ct)
    if bt: tight.append(m)
print(f'{n} moduli 3..5000 prime to 5: brute force and criterion agree on all.')
print(f'tight: {len(tight)}:', tight)
