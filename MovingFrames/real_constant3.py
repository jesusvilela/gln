"""Phase 136: closed-form maximal-depth constant in Z[sqrt3] (eps = 2+sqrt3, norm +1), depth modulo
H = <-1, eps>. eps = (1+sqrt3)^2/2 is a square in G iff (2/p) = -(3/p)... explicitly: inert p needs
(2/p) = -1, split p needs (2/p) = 1. With 4 | n this leaves p = 1, 19 mod 24, where the square law
obstructs iff (N/p) = 1. The 2-, 3- and l-parts are averaged exactly over p mod 96 l; q >= 5, q != l,
give 1 - 1/(q^2 (q-1)). Usage: real_constant3.py N [N ...]"""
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
P5 = 1.0
for q in range(5, L):
    if sv[q]: P5 *= 1 - 1 / (q * q * (q - 1))
for N in map(int, sys.argv[1:]):
    l = abs(N); M = 96 * l; t = c = ti = 0
    for p in range(1, M, 2):
        if gcd(p, 6 * l) != 1: continue
        e = jac(3, p); n = p - e
        A2 = p % 24 in (1, 19) and jac(N, p) == 1
        o3 = 1 / 9 if n % 3 == 0 else 0
        ol = 1 / l**2 if n % l == 0 else 0
        t += (not A2) * (1 - o3) * (1 - ol); c += 1
    corr = 1 / (1 - 1 / (l * l * (l - 1))) if l >= 5 else 1
    C = P5 * corr * t / c
    Ci = 7 / 8 * P5 * (1 - 1 / 18)
    print(f'N = {N}: C = {C:.6f}   (3-part treated as independent, away from l: {Ci:.6f})')
