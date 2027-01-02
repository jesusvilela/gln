"""Phase 134: a closed-form maximal-depth constant in Z[sqrt2] (depth modulo units).
C(N) = E_{p mod 8l}[(1 - A2)(1 - [l | n]/l^2)] * prod_{q odd, q != l} (1 - 1/(q^2 (q-1))),
A2 = [p = 1 mod 8 and (N/p) = 1], n = p - (2/p), l = |N|. Usage: real_constant.py N [N ...]"""
import sys
from math import gcd
L = 10**7
sv = bytearray([1]) * L; sv[0] = sv[1] = 0
for i in range(2, int(L ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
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
P = 1.0
for q in range(3, L):
    if sv[q]: P *= 1 - 1 / (q * q * (q - 1))
for N in map(int, sys.argv[1:]):
    l = abs(N); M = 8 * l; t = c = 0
    for p in range(1, 4 * M, 2):                 # p mod 4*8l covers the Jacobi symbol's period
        if gcd(p, 2 * l) != 1: continue
        e = 1 if p % 8 in (1, 7) else -1; n = p - e
        A2 = p % 8 == 1 and jac(N, p) == 1
        t += (not A2) * (1 - (1 / l**2 if n % l == 0 else 0)); c += 1
    print(f'N = {N}: C = {P / (1 - 1/(l*l*(l-1))) * t / c:.6f}')
