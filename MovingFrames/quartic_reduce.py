"""Phase 92: check the reduction of the quartic law at p = 1 mod 16:
collision at B/4  <=>  (g mod pi / p)_2 = (l/p)_4.
Phase 93: at p = 15 mod 16, collision at B/4 <=> g^((p^2-1)/4) = 1 mod p.
Pure Python."""
import sys, math
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
sv = bytearray([1]) * (N + 1); sv[0] = sv[1] = 0
for i in range(2, int(N ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
def mul(x, y, m): u, v = x; c, d = y; return ((u*c - v*d) % m, (u*d + v*c) % m)
def pw(x, n, m):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x, m)
        x = mul(x, x, m); n >>= 1
    return r
def two_squares(p):  # p = a^2 + b^2 via a square root of -1
    x = next(pow(c, (p - 1) // 4, p) for c in range(2, p) if pow(c, (p - 1) // 2, p) == p - 1)
    a, b = p, x
    while b * b > p: a, b = b, a % b
    return b, math.isqrt(p - b * b)
tot = bad = 0
for (A, Bi) in [(2,1),(2,3),(1,4),(2,5),(1,6),(4,5),(2,7),(5,6),(3,8),(5,8),(4,9),(1,10)]:
    l = A*A + Bi*Bi
    for p in range(17, N + 1, 16):
        if not sv[p] or p == l or pow(l, (p - 1) // 2, p) != 1: continue
        B = (p - 1) // 4
        u, w = pw((A, Bi), B // 4, p), pw((A, -Bi % p), B // 4, p)
        col = any(mul(e, u, p) == w for e in [(1, 0), (p-1, 0), (0, 1), (0, p-1)])
        a, b = two_squares(p)
        i_mod = (-a * pow(b, -1, p)) % p            # i mod pi, pi = a + b i
        gpi = (A + Bi * i_mod) % p
        lhs = pow(gpi, (p - 1) // 2, p)             # (g mod pi / p)_2
        rhs = pow(l, (p - 1) // 4, p)               # (l/p)_4
        tot += 1; bad += col != (lhs == rhs)
print(f'{tot} cases (p = 1 mod 16, twelve l); disagreements with the reduction: {bad}')

tot = bad = 0
for (A, Bi) in [(2,1),(2,3),(1,4),(2,5),(1,6),(4,5),(2,7),(5,6),(3,8),(5,8),(4,9),(1,10)]:
    l = A*A + Bi*Bi
    for p in range(15, N + 1, 16):
        if not sv[p] or p == l or pow(l, (p - 1) // 2, p) != 1: continue
        B = (p + 1) // 4
        u, w = pw((A, Bi), B // 4, p), pw((A, -Bi % p), B // 4, p)
        col = any(mul(e, u, p) == w for e in [(1, 0), (p-1, 0), (0, 1), (0, p-1)])
        tot += 1; bad += col != (pw((A, Bi), (p * p - 1) // 4, p) == (1, 0))
print(f'{tot} cases (p = 15 mod 16, twelve l); disagreements with g^((p^2-1)/4) = 1: {bad}')
