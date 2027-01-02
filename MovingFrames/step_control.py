"""Phase 71 control: r(p^(k+1)) / r(p^k) for odd primes p < 200, p != 5,
p^(k+1) < 10^7, k >= 1, with r found among divisors of p^k r(p) ... by
fast exponentiation and checked against plain iteration when p^(k+1) <
20000. No external packages."""
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n**.5) + 1))
def mul(x, y, m): a, b = x; c, d = y; return ((a*c - b*d) % m, (a*d + b*c) % m)
def pw(x, n, m):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x, m)
        x = mul(x, x, m); n >>= 1
    return r
def coll(j, m):
    u, w = pw((2, 1), j, m), pw((2, m - 1), j, m)
    return any(mul(e, u, m) == w for e in [(1, 0), (m-1, 0), (0, 1), (0, m-1)])
def least(cands, m): return min(d for d in cands if coll(d, m))
def divs(n): return [d for d in range(1, n + 1) if n % d == 0]
def depth(m):
    units = [(1, 0), (m-1, 0), (0, 1), (0, m-1)]; u = w = (1, 0)
    for s in range(1, 4 * m * m):
        u, w = mul(u, (2, 1), m), mul(w, (2, m-1), m)
        if any(mul(e, u, m) == w for e in units): return s
steps = 0
for p in range(3, 200):
    if not isprime(p) or p == 5: continue
    B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
    r = least(divs(B), p); q = p
    while q * p < 10**7:
        r2 = least([r, p * r], q * p)      # r(q p) is r or p r (proved step law)
        if q * p < 20000: assert depth(q * p) == r2, (p, q)
        assert r2 == p * r, (p, q, r, r2)
        r, q = r2, q * p; steps += 1
print(f'{steps} steps p^k -> p^(k+1) (odd p < 200, p != 5, p^(k+1) < 10^7): factor p every time.')
