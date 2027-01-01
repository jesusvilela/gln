"""Phase 80 control: primes p with r_l(p^2) = r_l(p), for split primes l,
found by the collision test mod p^2 at depth B = (p -+ 1)/4, and checked
against a direct computation of r_l(p^2) for p < 3000. Pure Python."""
import sys, math
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
sv = bytearray([1]) * (N + 1); sv[0] = sv[1] = 0
for i in range(2, int(N ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
def mul(x, y, m): a, b = x; c, d = y; return ((a*c - b*d) % m, (a*d + b*c) % m)
def pw(x, n, m):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x, m)
        x = mul(x, x, m); n >>= 1
    return r
def mk(g, m): return (g[0] % m, g[1] % m)
def coll(g, j, m):
    u, w = pw(mk(g, m), j, m), pw(mk((g[0], -g[1]), m), j, m)
    return any(mul(e, u, m) == w for e in [(1, 0), (m-1, 0), (0, 1), (0, m-1)])
def divisors(n):
    small = [d for d in range(1, math.isqrt(n) + 1) if n % d == 0]
    return sorted(set(small + [n // d for d in small]))
def depth(g, m, cands): return min(d for d in cands if coll(g, d, m))
def poisson_interval(lam, lo=0.005, hi=0.995):
    c, k, t = 0.0, 0, math.exp(-lam); a = None
    while True:
        c += t
        if a is None and c >= lo: a = k
        if c >= hi: return a, k
        k += 1; t *= lam / k
res, lam = {}, 0.0
LS = tuple(int(x) for x in sys.argv[2].split(',')) if len(sys.argv) > 2 else (5, 13, 17, 29, 37, 41)
for l in LS:
    a = next(x for x in range(1, l) if math.isqrt(l - x*x) ** 2 == l - x*x); g = (a, math.isqrt(l - a*a))
    hits = []
    for p in range(3, N + 1):
        if not sv[p] or p == l: continue
        B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
        ex = coll(g, B, p * p)
        if p < 3000:                                 # direct check of the criterion
            r1 = depth(g, p, divisors(B))
            r2 = depth(g, p * p, [d for d in divisors(p * B) if d % r1 == 0])
            assert ex == (r2 == r1), (l, p, r1, r2)
        if ex: hits.append(p)
        if l != 5: lam += 1 / p
    res[l] = hits
    print(f'l = {l} (g = {g[0]}+{g[1]}i): exceptional primes below {N}: {hits}')
tot = sum(len(res[l]) for l in res if l != 5)
lo, hi = poisson_interval(lam)
print(f'total for l != 5: {tot}; lambda = {lam:.2f}; 99% Poisson interval [{lo}, {hi}]')
ok = lo <= tot <= hi and res.get(5, [463]) == [463]
if N >= 10**7: print('count inside the 99% interval' + (' and l = 5 gives [463]' if 5 in res else '') if ok else 'KILL: a prediction failed')
else: print('criterion checked below 3000; counts not judged below N = 1e7')
