"""Phase 136 (from phase 133): depth modulo units in Z[sqrt D]; H = <-1, u>, u a norm-one unit.
G = norm-one elements mod p (cyclic, order n = p - (2/p)); H = <-1, eps^2>, eps = 1+sqrt2,
the image of the norm-one units; r = order of z = conj(g)/g in G/H, m = |G/H| = n/h.
Model (from p and eps only): z uniform in G given the square law (z square iff (N g / p) = 1,
phase 131), pushed to G/H. Usage: real_depth_d.py model|run N a b LO D ua ub"""
import sys
from math import gcd
from array import array
mode, N, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
LO = int(sys.argv[5]); D = int(sys.argv[6]); U = (int(sys.argv[7]), int(sys.argv[8]))
Ng = a*a - D*b*b
spf = array('I', [0]) * (N + 2)
for i in range(2, N + 2):
    if spf[i] == 0:
        for j in range(i, N + 2, i):
            if spf[j] == 0: spf[j] = i
def fac(m):
    d = {}
    while m > 1: q = spf[m]; d[q] = d.get(q, 0) + 1; m //= q
    return d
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
def mul(x, y, M): return ((x[0]*y[0] + D*x[1]*y[1]) % M, (x[0]*y[1] + x[1]*y[0]) % M)
def pw(x, k, M):
    r = (1, 0)
    while k:
        if k & 1: r = mul(r, x, M)
        x = mul(x, x, M); k >>= 1
    return r
def order(x, n, F, M):      # order of x in a group of order n (x^n = 1)
    d = n
    for q in F:
        while d % q == 0 and pw(x, d // q, M) == (1, 0): d //= q
    return d
f = lambda q, e: (q**(2*e+1) + 1) / ((q + 1) * q**(2*e))
E2 = U
S1 = S0 = T1 = T0 = So = So2 = 0.0; To = 0; cnt = 0
bad2 = bad3 = 0                                   # phase 134: exceptions to (2 | m iff p = 1 mod 8 for D=2, 1 or 19 mod 24 for D=3)
for p in range(max(LO, 3), N + 1):
    if spf[p] != p or abs(Ng) % p == 0 or D % p == 0: continue
    n = p - jac(D, p); F = fac(n)
    oe = order(E2, n, F, p); h = oe * 2 // gcd(oe, 2)            # |<-1, eps^2>| = lcm(2, ord eps^2)
    m = n // h; Fm = fac(m)
    bad2 += (m % 2 == 0) != (jac(-D, p) == 1 and jac(2 + 2 * U[0], p) == 1)    # phase 141: the phase 138 rule
    bad3 += n % 3 == 0 and m % 3 != 0
    unc = 1.0
    for q, e in Fm.items(): unc *= f(q, e)
    inG2 = (n // 2) % h == 0                                        # H inside G^2
    cond = unc
    if inG2 and m % 2 == 0:
        k = Fm[2]; rest = unc / f(2, k)
        cond = rest * (0.5 * f(2, k - 1) if jac(Ng, p) == 1 else 1.0)
    S1 += cond; S0 += unc; cnt += 1
    # maximal-depth probability
    u1 = 1.0
    for q in Fm: u1 *= 1 - 1 / q
    c1 = u1
    if inG2 and m % 2 == 0: c1 = 0.0 if jac(Ng, p) == 1 else 2 * u1     # generator needs a non-square
    T1 += c1; T0 += u1
    if mode == 'run':
        gc = (a, -b)
        d = n
        for q in F:
            while d % q == 0 and pw(gc, d // q, p) == pw((a, b), d // q, p): d //= q
        o = d // gcd(d, h); x = o / m; So += x; So2 += x * x; To += (o == m)
mc, mu, pc, pu = S1 / cnt, S0 / cnt, T1 / cnt, T0 / cnt
print(f'{a}+{b}s (N = {Ng}): {cnt} primes; mean r/m: conditional {mc:.6f}, unconditional {mu:.6f}; maximal: conditional {pc:.6f}, unconditional {pu:.6f}')
if mode == 'run':
    mo = So / cnt; se = ((So2 / cnt - mo * mo) / cnt) ** .5; po = To / cnt; sp = (pc * (1 - pc) / cnt) ** .5
    print(f'   observed mean {mo:.6f} (SE {se:.6f}): conditional {(mo-mc)/se:+.2f} SE, unconditional {(mo-mu)/se:+.2f} SE')
    print(f'   observed maximal {po:.6f}: conditional {(po-pc)/sp:+.2f} SE, unconditional {(po-pu)/sp:+.2f} SE')
    print(f'   exceptions to (2 | m iff (-D/p) = ((2 + tr u)/p) = 1): {bad2}; primes with 3 | n but 3 not dividing m: {bad3}')
