"""Phase 141: closed-form maximal-depth constant in Z[sqrt5], unit index 3 (eps = 2+sqrt5 = phi^3),
H = <-1, u>, u = eps^2 = 9+4 sqrt5. Since u is a cube whenever 3 | n, 3 | m exactly when 3 | n and the
q = 3 factor is 1 - [3|n]/3, not the generic 1 - [3|n]/9. 2-obstruction (phase 138): (-5/p) = (20/p) = 1.
The 2-, 3-, 5- and l-parts are averaged exactly over p mod 120 l. Usage: real_constant5.py N [N ...]"""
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
P7 = 1.0
for q in range(7, L):
    if sv[q]: P7 *= 1 - 1 / (q * q * (q - 1))
for N in map(int, sys.argv[1:]):
    l = abs(N); M = 120 * l; t = tn = c = 0
    for p in range(1, M, 2):
        if gcd(p, 30 * l) != 1: continue
        n = p - jac(5, p)
        A2 = jac(-5, p) == 1 and jac(20, p) == 1 and jac(N, p) == 1
        o5 = 1 / 25 if n % 5 == 0 else 0
        ol = 1 / l**2 if (l >= 7 and n % l == 0) else 0
        b = (not A2) * (1 - o5) * (1 - ol); c += 1
        t += b * (1 - (1 / 3 if n % 3 == 0 else 0)); tn += b * (1 - (1 / 9 if n % 3 == 0 else 0))
    corr = 1 / (1 - 1 / (l * l * (l - 1))) if l >= 7 else 1
    print(f'N = {N}: C (unit index 3) = {P7 * corr * t / c:.6f}   generic 3-factor = {P7 * corr * tn / c:.6f}')
