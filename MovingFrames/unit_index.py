"""Phase 140: unit index [O_K^x : Z[sqrt d]^x] for squarefree d = 1 mod 4 (it is 1 or 3), decided
exactly: index 3 iff the fundamental unit eps of Z[sqrt d] equals +-eta^3 with eta = (a + b sqrt d)/2,
a, b odd.  Usage: unit_index.py LO HI   (prints the index-3 d)"""
import sys
from math import isqrt
from fractions import Fraction
from decimal import Decimal, getcontext
getcontext().prec = 80
exec(open(__file__.replace('unit_index.py', 'unit_two_density.py')).read().split("def jac(")[0].split("N = int(sys.argv[1])")[1].replace("sv = bytearray([1]) * (N + 1); sv[0] = sv[1] = 0\nfor i in range(2, isqrt(N) + 1):\n    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))\n", ""))
def index3(d):
    if d % 4 != 1: return False
    x, y, s = pell(d)
    e = Decimal(x) + Decimal(y) * Decimal(d).sqrt()
    for sg in (1, -1):
        r = (e ** (Decimal(1) / 3))
        for Nn in (1, -1):                       # eta * conj(eta) = Nn
            a = int((r + Nn / r).to_integral_value()); b = int(((r - Nn / r) / Decimal(d).sqrt()).to_integral_value())
            for A, Bq in ((a, b), (a, -b), (-a, b), (-a, -b)):
                if A % 2 and Bq % 2:
                    # (A + B sqrt d)^3 / 8 == sg*(x + y sqrt d) ?
                    c0 = A**3 + 3*A*Bq*Bq*d; c1 = 3*A*A*Bq + Bq**3*d
                    if c0 == 8*sg*x and c1 == 8*sg*y: return True
    return False
if __name__ == '__main__':
    LO, HI = int(sys.argv[1]), int(sys.argv[2])
    print([d for d in range(LO, HI + 1) if sqfree(d) and index3(d)])
