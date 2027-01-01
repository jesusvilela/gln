"""Phase 76 control: r(MN) = lcm(r(M), r(N)) * ord(u_M / u_N) for coprime
M, N >= 3 prime to 5, MN < 3000. r by plain iteration; units found by search.
Units are encoded as exponents of i: i^e, e in 0..3. Pure Python."""
from math import gcd
def mul(x, y, m): a, b = x; c, d = y; return ((a*c - b*d) % m, (a*d + b*c) % m)
U = [(1, 0), (0, 1), (-1, 0), (0, -1)]           # i^0, i^1, i^2, i^3
def unit_at(j, m):
    u = w = (1, 0)
    for _ in range(j): u, w = mul(u, (2, 1), m), mul(w, (2, m - 1), m)
    hits = [e for e, t in enumerate(U) if mul(u, (t[0] % m, t[1] % m), m) == w]
    return hits
def depth(m):
    u = w = (1, 0)
    for s in range(1, 4 * m * m):
        u, w = mul(u, (2, 1), m), mul(w, (2, m - 1), m)
        if any(mul(u, (t[0] % m, t[1] % m), m) == w for t in U): return s
R = {m: depth(m) for m in range(3, 1000) if m % 5}
pairs = 0; tally = {1: 0, 2: 0, 4: 0}
for M in range(3, 1000):
    if M % 5 == 0: continue
    for N in range(M + 1, 3000 // M + 1):
        if N % 5 == 0 or gcd(M, N) != 1 or M * N >= 3000: continue
        L = R[M] * R[N] // gcd(R[M], R[N])
        hM, hN = unit_at(L, M), unit_at(L, N)
        assert len(hM) == 1 and len(hN) == 1, (M, N)      # uniqueness for m >= 3
        d = (hM[0] - hN[0]) % 4
        o = {0: 1, 2: 2, 1: 4, 3: 4}[d]
        r = depth(M * N)
        assert r == L * o, (M, N, r, L, o)
        tally[o] += 1; pairs += 1
print(f'{pairs} coprime pairs 3 <= M < N, MN < 3000, prime to 5: r(MN) = lcm * ord(u_M/u_N) every time; factors {tally}')
