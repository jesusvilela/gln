"""Phase 75 control: the predicted density C of primes with r(p) = (p -+ 1)/4,
and a test that no congruence mod 20q forces z to be a q-th power (q odd).
Pure Python; the chi-square tail uses the Wilson-Hilferty approximation."""
import sys, math
N = int(sys.argv[1]) if len(sys.argv) > 1 else 5000000
sv = bytearray([1]) * (N + 1); sv[0] = sv[1] = 0
for i in range(2, int(N ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
def B_of(p): return (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
# F40: joint 2- and 5-parts, averaged over the units mod 40
F, units = 0.0, [r for r in range(40) if math.gcd(r, 40) == 1]
for r in units:
    # B mod 8-information: B even iff p = 1 or 7 mod 8; 5 | B iff p = -+1 mod 5 matching the class
    even = r % 8 in (1, 7)
    two_ok = (not even) or (r % 5 in (2, 3))          # square law (Phase 74)
    five = (r % 4 == 3 and r % 5 == 4) or (r % 4 == 1 and r % 5 == 1)
    F += two_ok * (0.8 if five else 1.0)
F /= len(units)
L = 10 ** 7
ls = bytearray([1]) * (L + 1); ls[0] = ls[1] = 0
for i in range(2, int(L ** .5) + 1):
    if ls[i]: ls[i*i::i] = bytearray(len(ls[i*i::i]))
prod = 1.0
for q in range(3, L + 1):
    if ls[q] and q != 5: prod *= 1 - 1 / (q * (q - 1))
C = F * prod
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
def pf(n):
    f, q = [], 2
    while q * q <= n:
        if n % q == 0:
            f.append(q)
            while n % q == 0: n //= q
        q += 1
    if n > 1: f.append(n)
    return f
att = n = 0
cls = {q: {} for q in (3, 7, 11)}
for p in range(3, N + 1):
    if not sv[p] or p == 5: continue
    B = B_of(p); qs = pf(B); n += 1
    ev = {q: coll(B // q, p) for q in qs}
    att += not any(ev.values())
    for q in cls:
        if q in ev:
            c = cls[q].setdefault(p % (20 * q), [0, 0]); c[0] += ev[q]; c[1] += 1
obs = att / n
print(f'F40 = {F:.6f}, odd product = {prod:.6f}, C = {C:.6f}')
print(f'{n} primes below {N}: proportion {obs:.6f}, gap {100*(obs-C)/C:+.3f}%')
ok = abs(obs - C) / C < 0.005
for q, d in cls.items():
    chi = sum((a - t / q) ** 2 / (t / q * (1 - 1 / q)) for a, t in d.values()); k = len(d)
    zwh = ((chi / k) ** (1/3) - (1 - 2 / (9 * k))) / math.sqrt(2 / (9 * k))
    pval = 0.5 * math.erfc(zwh / math.sqrt(2))
    print(f'q = {q}: {k} classes mod {20*q}, chi2 = {chi:.1f}, p-value = {pval:.3f}')
    ok = ok and pval > 0.001
print('P130 and P131 hold' if ok else 'KILL: a prediction failed')
