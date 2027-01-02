"""Phase 129: index distribution (m/r bucketed 1..8, 9+) and, originally phase 128, mean depth E[r/m] in Z[omega] (u = 6) and Z[sqrt-2] (u = 2), m = n/u,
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

from collections import Counter
BK = list(range(1, 9)) + ['9+']
bk = lambda i: i if i <= 8 else '9+'
def local(q, k, cond):   # distribution of the index exponent for q^k; cond: None, or True (q-th power) / False
    if k == 0: return {1: 1.0}
    uni = lambda kk, shift: {q**(j+shift): ((q-1)/q**(j+1) if j < kk else 1/q**kk) for j in range(kk+1)}
    if cond is None: return uni(k, 0)
    if cond is False: return {1: 1.0}
    return uni(k - 1, 1)
def conv(A, Bd):
    C = {}
    for x, px in A.items():
        for y, py in Bd.items():
            z = x * y if x != 10**9 and y != 10**9 else 10**9
            if z > 8: z = 10**9
            C[z] = C.get(z, 0) + px * py
    return C
E1 = Counter(); E0 = Counter(); O = Counter(); cnt = 0
for p in range(7, N + 1):
    if spf[p] != p or p == l: continue
    eps = (1 if p % 3 == 1 else -1) if R == 'w' else (1 if p % 8 in (1, 3) else -1)
    n = p - eps; F = fac(n); D1 = {1: 1.0}; D0 = {1: 1.0}
    for q, e in F.items():
        k = e - (1 if q in (2, 3) and u % q == 0 else 0)
        c = None
        if q == 2: c = jac(l, p) == 1
        elif q == 3 and R == 'w':
            kk = wk.index(pow((eps * p) % l, (l - 1) // 3, l)); c = (mt * (n // 3) - eps * kk) % 3 == 0
        if k > 0 or c is not None:
            D1 = conv(D1, local(q, k, c if k > 0 else None)); D0 = conv(D0, local(q, k, None))
    for x, px in D1.items(): E1[bk(x) if x != 10**9 else '9+'] += px
    for x, px in D0.items(): E0[bk(x) if x != 10**9 else '9+'] += px
    cnt += 1
    if mode == 'run':
        d = n
        for q in F:
            while d % q == 0 and pw(gc, d // q, p) == pw((a, b), d // q, p): d //= q
        o = d // __import__('math').gcd(d, u); O[bk((n // u) // o)] += 1
print(f'{R} {a}+{b}, l = {l}: {cnt} primes')
print('  index   ', ' '.join(f'{str(k):>9}' for k in BK))
print('  cond    ', ' '.join(f'{E1[k]:9.1f}' for k in BK))
print('  uncond  ', ' '.join(f'{E0[k]:9.1f}' for k in BK))
if mode == 'run':
    from math import lgamma, log, exp
    print('  observed', ' '.join(f'{O[k]:9d}' for k in BK))
    for name, E in (('conditional', E1), ('unconditional', E0)):
        x2 = sum((O[k] - E[k])**2 / E[k] for k in BK if E[k] > 0); df = sum(1 for k in BK if E[k] > 0) - 1
        # chi-square upper tail via regularized gamma (series / continued fraction)
        def Q(s, x):
            if x < s + 1:
                t = 1 / s; sm = t; n_ = s
                while t > 1e-15 * sm: n_ += 1; t *= x / n_; sm += t
                return 1 - sm * exp(-x + s * log(x) - lgamma(s))
            b_ = x + 1 - s; c_ = 1e300; d_ = 1 / b_; h = d_
            for i in range(1, 500):
                an = -i * (i - s); b_ += 2; d_ = an * d_ + b_; d_ = 1 / d_; c_ = b_ + an / c_; h *= d_ * c_
            return exp(-x + s * log(x) - lgamma(s)) * h
        print(f'  {name}: chi2 = {x2:.2f}, df = {df}, p = {Q(df/2, x2/2):.3g}')
