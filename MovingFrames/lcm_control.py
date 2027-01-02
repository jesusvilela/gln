"""Phase 68 control: L | r(MN) | 4L with L = lcm(r(M), r(N)), for M, N
coprime to each other and to 5, MN < 3000. r by direct iteration as in
ray_control.py. No external packages."""
from math import gcd
from collections import Counter
def mul(x, y, m): a, b = x; c, d = y; return ((a*c - b*d) % m, (a*d + b*c) % m)
def depth(m):
    units = [(1 % m, 0), ((m-1) % m, 0), (0, 1 % m), (0, (m-1) % m)]; u = w = (1 % m, 0)
    for s in range(1, 4 * m * m + 2):
        u, w = mul(u, (2, 1), m), mul(w, (2, m-1), m)
        if any(mul(e, u, m) == w for e in units): return s
R = {m: depth(m) for m in range(2, 3000) if gcd(m, 5) == 1}
c = Counter()
for M in R:
    for N in R:
        if M < N and M * N < 3000 and gcd(M, N) == 1:
            L = R[M] * R[N] // gcd(R[M], R[N]); r = R[M * N]
            assert r % L == 0 and (4 * L) % r == 0, (M, N, r, L)
            c[r // L] += 1
print(f'{sum(c.values())} coprime pairs with MN < 3000: L | r(MN) | 4L every time.')
print('ratio counts r(MN)/L:', dict(sorted(c.items())))
