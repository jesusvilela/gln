"""Phase 105: in the cases left undetermined by phase 103 (z a fourth power,
v = v2(4B) >= 3), compare the distribution of rho/r with the random model
P(1) = P(2) = 2^-(v-2), P(4) = rest (v = 3: 1/2, 1/2). Usage: unit_random.py N"""
import sys, math
from collections import defaultdict, Counter
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1000000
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
def v2(n): return (n & -n).bit_length() - 1
def model(v):
    if v == 3: return {1: .5, 2: .5, 4: 0.}
    q = 2.0 ** -(v - 2); return {1: q, 2: q, 4: 1 - 2 * q}
obs = defaultdict(Counter); exp = defaultdict(lambda: defaultdict(float))
for (a, b) in [(2,1),(2,3),(1,4),(2,5),(1,6),(4,5),(2,7),(5,6),(3,8),(5,8),(4,9),(1,10)]:
    l = a*a + b*b; q4 = {pow(x, 4, l) for x in range(1, l)}
    for p in range(3, N + 1):
        if not sv[p] or p == l or pow(l, (p - 1) // 2, p) != 1: continue
        eps = 1 if p % 4 == 1 else -1
        B = (p - eps) // 4; v = v2(4 * B)
        if v < 3 or (eps * p) % l not in q4: continue
        # s: how many times z = g/conj g can be square-rooted in the 2-part
        odd = (4 * B) >> v
        s = 0
        while s < v:
            e = (4 * B) >> (s + 1)            # z is a 2^(s+1)-th power iff z^(4B/2^(s+1)) = 1
            if pw((a, b), e, p) == pw((a, -b % p), e, p): s += 1
            else: break
        k = min(v, 7); obs[k][min(4, 2 ** (v - s))] += 1
        for o, pr in model(v).items(): exp[k][o] += pr
tot = 0.; dof = 0
def chi_sf(x, k):       # survival function of chi-square, via regularized gamma series
    a, t = k / 2, x / 2
    if t == 0: return 1.0
    s = term = 1.0 / a; n = 0
    while term > 1e-15 * s:
        n += 1; term *= t / (a + n); s += term
    return 1 - s * math.exp(-t + a * math.log(t) - math.lgamma(a))
for k in sorted(obs):
    cells = [o for o in (1, 2, 4) if exp[k][o] > 0]
    x = sum((obs[k][o] - exp[k][o]) ** 2 / exp[k][o] for o in cells)
    d = len(cells) - 1; tot += x; dof += d
    print(f'v {"≥" if k == 7 else "="} {k}: n = {sum(obs[k].values())}, observed {dict(obs[k])}, '
          f'expected { {o: round(exp[k][o]) for o in cells} }, chi2 = {x:.2f} (dof {d}), p = {chi_sf(x, d):.3f}')
print(f'pooled chi2 = {tot:.2f} (dof {dof}), p = {chi_sf(tot, dof):.3f}')
