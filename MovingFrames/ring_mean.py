"""Phase 128: mean depth E[r/m] in Z[omega] (u = 6) and Z[sqrt-2] (u = 2), m = n/u,
r = order of z = conj(g)/g in G/mu_u, n = p - eps. Per-prime model: z uniform in G
conditioned on the proved or tested laws (square law; in Z[omega] also the cubic law
of phase 124). Usage: ring_mean.py model|run N R a b"""
import sys
from array import array
mode, N, R, a, b = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
u = 6 if R == 'w' else 2
l = a*a - a*b + b*b if R == 'w' else a*a + 2*b*b
spf = array('I', [0]) * (N + 2)
for i in range(2, N + 2):
    if spf[i] == 0:
        for j in range(i, N + 2, i):
            if spf[j] == 0: spf[j] = i
def fac(m):
    d = {}
    while m > 1: q = spf[m]; d[q] = d.get(q, 0) + 1; m //= q
    return d
f = lambda q, e: (q**(2*e+1) + 1) / ((q + 1) * q**(2*e))   # E[ord/size], uniform in C_{q^e}
def mul(x, y, M):
    p, q = x; r, s = y
    return ((p*r - q*s) % M, (p*s + q*r - q*s) % M) if R == 'w' else ((p*r - 2*q*s) % M, (p*s + q*r) % M)
def pw(x, k, M):
    res = (1, 0)
    while k:
        if k & 1: res = mul(res, x, M)
        x = mul(x, x, M); k >>= 1
    return res
def jac(x, n):
    x %= n; r = 1
    while x:
        while x % 2 == 0:
            x //= 2
            if n % 8 in (3, 5): r = -r
        x, n = n, x
        if x % 4 == 3 and n % 4 == 3: r = -r
        x %= n
    return r
gc = (a - b, -b) if R == 'w' else (a, -b)
if R == 'w':
    mt = next(m for m in range(3) if (lambda h: h[1] % 3 == 0 and h[0] % 3 != 0)(mul(pw((0, 1), 2*m, 3), (a, b), 3)))
    w = (-a * pow(b, -1, l)) % l; wk = [pow(w, k, l) for k in range(3)]
S1 = S0 = So = So2 = 0.0; cnt = 0
for p in range(7, N + 1):
    if spf[p] != p or p == l: continue
    eps = (1 if p % 3 == 1 else -1) if R == 'w' else (1 if p % 8 in (1, 3) else -1)
    n = p - eps; F = fac(n)
    uncond = cond = 1.0
    for q, e in F.items():
        k = e - (1 if q in (2, 3) and u % q == 0 else 0)        # exponent of q in m
        uncond *= f(q, k)
        if q == 2:
            sq = jac(l, p) == 1
            cond *= (0.5 * f(2, k - 1) if k >= 1 else 1.0) if sq else 1.0
        elif q == 3 and R == 'w':
            kk = wk.index(pow((eps * p) % l, (l - 1) // 3, l))
            cube = (mt * (n // 3) - eps * kk) % 3 == 0
            cond *= (f(3, k - 1) / 3 if k >= 1 else 1.0) if cube else 1.0
        else:
            cond *= f(q, k)
    S1 += cond; S0 += uncond; cnt += 1
    if mode == 'run':
        d = n
        for q in F:
            while d % q == 0 and pw(gc, d // q, p) == pw((a, b), d // q, p): d //= q
        o = d // __import__('math').gcd(d, u)       # order of z^u = order of the image in G/mu_u
        x = o / (n // u); So += x; So2 += x * x
if mode == 'model':
    print(f'{R} {a}+{b}, l = {l}: {cnt} primes; conditional model {S1/cnt:.6f}, unconditional {S0/cnt:.6f}')
else:
    mo = So / cnt; se = ((So2 / cnt - mo * mo) / cnt) ** .5
    print(f'{R} {a}+{b}, l = {l}: {cnt} primes; observed {mo:.6f} (SE {se:.6f}); conditional {S1/cnt:.6f} ({(mo-S1/cnt)/se:+.2f} SE); unconditional {S0/cnt:.6f} ({(mo-S0/cnt)/se:+.2f} SE)')
