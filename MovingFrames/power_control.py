"""Phase 69 control. For odd primes p <= 10^6, p != 5: find r(p) among the
divisors of (p -+ 1)/4 by fast exponentiation, then test whether the
collision also holds mod p^2 (so r(p^2) = r(p)). For p < 2000, recompute
r(p) and r(p^2) by plain iteration instead. No external packages."""
N = 10**6
sieve = bytearray([1]) * (N + 1); sieve[0] = sieve[1] = 0
for i in range(2, int(N**.5) + 1):
    if sieve[i]: sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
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
def divisors(n):
    ds, x, f = [1], n, 2
    while f * f <= x:
        e = 0
        while x % f == 0: x //= f; e += 1
        if e: ds = [d * f**k for d in ds for k in range(e + 1)]
        f += 1
    if x > 1: ds = ds + [d * x for d in ds]
    return sorted(ds)
def depth(m):
    units = [(1, 0), (m-1, 0), (0, 1), (0, m-1)]; u = w = (1, 0)
    for s in range(1, 4 * m * m):
        u, w = mul(u, (2, 1), m), mul(w, (2, m-1), m)
        if any(mul(e, u, m) == w for e in units): return s
exc, n = [], 0
for p in range(3, N + 1):
    if not sieve[p] or p == 5: continue
    n += 1
    B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
    r = next(d for d in divisors(B) if coll(d, p))
    same = coll(r, p * p)
    if p < 2000:
        r1, r2 = depth(p), depth(p * p)
        assert r1 == r and r2 == (r if same else p * r), (p, r1, r2, r)
    if same: exc.append((p, r))
print(f'{n} odd primes p <= {N}, p != 5. r(p^2) = r(p) only for:', exc)
print('all others: r(p^2) = p r(p) (plain iteration for p < 2000; fast test above)')
