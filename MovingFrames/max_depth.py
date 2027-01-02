"""Phase 107: proportion of primes p with r(p) = B (maximal ray depth), against
the Artin-type prediction 3/4 * prod_{q>=3} (1 - 1/(q(q-1))).
Usage: max_depth.py N a b [a b ...]   or   max_depth.py LO:N a b ...
The corrected prediction (phase 108) is A3 * (1/2 + 1/4 / (1 - 1/(l(l-1)))) per l."""
import sys, math
LO, N = (int(x) for x in sys.argv[1].split(':')) if ':' in sys.argv[1] else (3, int(sys.argv[1])); gs = [(int(sys.argv[i]), int(sys.argv[i+1])) for i in range(2, len(sys.argv), 2)]
sv = bytearray([1]) * (N + 2); sv[0] = sv[1] = 0
for i in range(2, int((N + 1) ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
spf = list(range(N // 4 + 2))          # smallest prime factor sieve up to N/4
for i in range(2, int((N // 4 + 1) ** .5) + 1):
    if spf[i] == i:
        for j in range(i*i, N // 4 + 2, i):
            if spf[j] == j: spf[j] = i
def pf(n):
    f = []
    while n > 1:
        q = spf[n]; f.append(q)
        while n % q == 0: n //= q
    return f
def mul(x, y, m): u, v = x; c, d = y; return ((u*c - v*d) % m, (u*d + v*c) % m)
def pw(x, n, m):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x, m)
        x = mul(x, x, m); n >>= 1
    return r
def coll(a, b, j, p):
    u, w = pw((a, b), j, p), pw((a, -b % p), j, p)
    return any(mul(e, u, p) == w for e in [(1, 0), (p-1, 0), (0, 1), (0, p-1)])
A3 = 1.0
for q in range(3, N + 1):
    if sv[q]: A3 *= 1 - 1 / (q * (q - 1))
pred = 0.75 * A3
n = hit = bad178 = 0
br = {'odd': [0, 0], 'even, (l/p) = -1': [0, 0]}
for (a, b) in gs:
    l = a*a + b*b
    for p in range(max(LO, 3), N + 1):
        if not sv[p] or p == l: continue
        B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
        full = not any(coll(a, b, B // q, p) for q in pf(B))
        n += 1; hit += full
        sq = pow(l, (p - 1) // 2, p) == 1
        if B % 2: br['odd'][0] += 1; br['odd'][1] += full
        elif not sq: br['even, (l/p) = -1'][0] += 1; br['even, (l/p) = -1'][1] += full
        if full and B % 2 == 0 and pow(l, (p - 1) // 2, p) == 1: bad178 += 1
corr = sum(A3 * (0.5 + 0.25 / (1 - 1 / ((a*a+b*b) * (a*a+b*b-1))) ) for a, b in gs) / len(gs)
obs = hit / n; se = math.sqrt(pred * (1 - pred) / n)
print(f'g = {gs}: {n} primes, r = B in {hit}, proportion {obs:.5f}; predicted {pred:.5f}; '
      f'deviation {(obs - pred) / se:+.2f} SE; corrected {corr:.5f}, deviation {(obs - corr) / se:+.2f} SE; P178 exceptions {bad178}')
if len(gs) == 1:
    l = gs[0][0] ** 2 + gs[0][1] ** 2
    for k, pr in (('odd', A3), ('even, (l/p) = -1', A3 / (1 - 1 / (l * (l - 1))))):
        m, h = br[k]; se = math.sqrt(pr * (1 - pr) / m)
        print(f'  branch B {k}: {m} primes, {h / m:.5f} vs {pr:.5f}, {(h / m - pr) / se:+.2f} SE')
