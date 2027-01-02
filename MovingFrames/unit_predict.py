"""Phase 103: predict rho(p)/r(p) from the square and quartic laws and
compare with a direct computation, for twelve g = a + b i. Pure Python.
Usage: unit_predict.py N"""
import sys, math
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
def pf(n):
    f, q = [], 2
    while q * q <= n:
        if n % q == 0:
            f.append(q)
            while n % q == 0: n //= q
        q += 1
    if n > 1: f.append(n)
    return f
def v2(n): return (n & -n).bit_length() - 1
allok = True
for (a, b) in [(2,1),(2,3),(1,4),(2,5),(1,6),(4,5),(2,7),(5,6),(3,8),(5,8),(4,9),(1,10)]:
    l = a*a + b*b; q4 = {pow(x, 4, l) for x in range(1, l)}
    det = bad = und = 0
    for p in range(3, N + 1):
        if not sv[p] or p == l: continue
        eps = 1 if p % 4 == 1 else -1
        B = (p - eps) // 4; v = v2(4 * B)
        # direct: rho = order of z in the group of order 4B; r = rho / gcd(rho, 4) is not assumed
        rho = 4 * B
        for q in pf(4 * B):
            while rho % q == 0 and pw((a, b), rho // q, p) == pw((a, -b % p), rho // q, p): rho //= q
        # r directly: order modulo units
        r = B
        for q in pf(B):
            while r % q == 0:
                u, w = pw((a, b), r // q, p), pw((a, -b % p), r // q, p)
                if any(mul(e, u, p) == w for e in [(1, 0), (p-1, 0), (0, 1), (0, p-1)]): r //= q
                else: break
        actual = rho // r
        if pow(l, (p - 1) // 2, p) != 1: pred = 4
        else:
            if v >= 3: four = (eps * p) % l in q4
            else: four = pow((eps * p) % l, (l - 1) // 4, l) == (1 if b % 2 == 0 else l - 1)
            if not four: pred = 2 if v == 2 else 4
            elif v == 2: pred = 1
            else: pred = None
        if pred is None: und += 1; continue
        det += 1; bad += pred != actual
    allok = allok and bad == 0
    print(f'g = {a}+{b}i: {det} determined, {und} undetermined; exceptions: {bad}')
print('P173 holds' if allok else 'KILL')
