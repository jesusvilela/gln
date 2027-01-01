"""Phase 89 control: the index k = B / r(p) for g = 2 + i, against a
random-element model with the square-law bit fixed. With a third argument
'quartic' the model also fixes the fourth-power bit found post hoc in
phase 89 (4 | B, p = +-1 mod 5: z is a fourth power iff p = +-1 mod 80).
Pure Python."""
import sys, math
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
K = 12
QUART = len(sys.argv) > 2 and sys.argv[2] == 'quartic'
LO = int(sys.argv[3]) if len(sys.argv) > 3 else 3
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
def coll(j, p):
    u, w = pw((2, 1), j, p), pw((2, p - 1), j, p)
    return any(mul(e, u, p) == w for e in [(1, 0), (p-1, 0), (0, 1), (0, p-1)])
def pf(n):
    f, q = {}, 2
    while q * q <= n:
        while n % q == 0: f[q] = f.get(q, 0) + 1; n //= q
        q += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def phi(n, f):  # n divides B, f = factorisation of B
    r = n
    for q in f:
        if n % q == 0: r = r // q * (q - 1)
    return r
obs = [0] * (K + 1); mu = [0.0] * (K + 1); var = [0.0] * (K + 1); bad = 0
for p in range(LO, N + 1):
    if not sv[p] or p == 5: continue
    B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
    f = pf(B); r = B
    for q in f:
        while r % q == 0 and coll(r // q, p): r //= q
    k = B // r
    sq = p % 5 in (1, 4)
    if B % 2 == 0 and (k % 2 == 0) != sq: bad += 1
    if QUART and B % 4 == 0 and sq and ((k % 4 == 0) != (p % 80 in (1, 79))): bad += 1
    if k <= K: obs[k] += 1
    for j in range(1, K + 1):
        if B % j: continue
        if B % 2: P = phi(B // j, f) / B
        elif QUART and B % 4 == 0 and sq:
            four = p % 80 in (1, 79)
            P = 4 * phi(B // j, f) / B if (j % 4 == 0 if four else j % 4 == 2) else 0.0
        elif (j % 2 == 0) == sq: P = 2 * phi(B // j, f) / B
        else: P = 0.0
        mu[j] += P; var[j] += P * (1 - P)
ok = bad == 0
print(f'primes in [{LO}, {N}]; square-law parity violations: {bad}')
for j in range(1, K + 1):
    z = (obs[j] - mu[j]) / math.sqrt(var[j]) if var[j] else 0.0
    ok = ok and abs(z) < 4
    print(f'k = {j:2d}: observed {obs[j]:6d}, model {mu[j]:9.1f}, z = {z:+.2f}')
print('all k within 4 sd' if ok else 'KILL: a prediction failed')
