"""Phase 146: Eisenstein discriminants (Stevenhagen). For squarefree d = 5 mod 8, the fundamental unit
eps_d = (a + b sqrt d)/2 of Q(sqrt d) comes from the continued fraction of (1 + sqrt d)/2 in exact
integers and is checked (a^2 - d b^2 = +-4). d is Eisenstein iff a, b are even (eps_d in Z[sqrt d],
unit index 1); otherwise the index is 3. Usage: eisenstein_disc.py DLO DHI [C1]"""
import sys
from math import isqrt
DLO, DHI = int(sys.argv[1]), int(sys.argv[2])
C1 = float(sys.argv[3]) if len(sys.argv) > 3 else 0.201   # phase 147: coefficient of d^(-1/6)
def sqfree(d):
    k = 3
    while k * k <= d:
        if d % (k * k) == 0: return False
        k += 2
    return True
def eps(d):
    # continued fraction of (P + sqrt d)/Q, start P = 1, Q = 2; convergents h/k approximate omega
    s = isqrt(d); P, Q = 1, 2
    h0, h1, k0, k1 = 0, 1, 1, 0
    while True:
        a = (P + s) // Q
        h0, h1 = h1, a * h1 + h0; k0, k1 = k1, a * k1 + k0
        P = a * Q - P; Q = (d - P * P) // Q
        # candidate unit h1 - k1 * omega_bar, omega_bar = (1 - sqrt d)/2  ->  (2 h1 - k1 + k1 sqrt d)/2
        A, B = 2 * h1 - k1, k1
        if A * A - d * B * B in (4, -4) and B > 0: return A, B
if __name__ == '__main__':
    E = T = 0
    bins = {}
    for d in range(DLO, DHI + 1):
        if d % 8 != 5 or not sqfree(d): continue
        A, B = eps(d); e = A % 2 == 0
        T += 1; E += e
        k = len(str(d)); b = bins.setdefault(k, [0, 0, 0.0]); b[0] += 1; b[1] += e; b[2] += 1/3 - C1 / d ** (1/6)
    for k in sorted(bins):
        n, e, pr = bins[k]; se = (pr / n * (1 - pr / n) * n) ** .5
        print(f'd with {k} digits: {n} d, {e} Eisenstein ({e/n:.4f}); 1/3 - C1/d^(1/6) predicts {pr:.1f} ({(e-pr)/se:+.2f} SE); flat 1/3 gives {(e-n/3)/se:+.2f} SE')
    print(f'total {T} d, {E} Eisenstein')
