"""Phase 32 control: the two counterexamples raised by external review, kept
as regressions. No external packages.

1. idealLabel is not multiplicative on mixed ideals: M = 11, I = (11), J = (2+i).
2. Over Z/4 the matrix predicate (C U - 1)(1 + S) = 0 holds for an orthogonal
   U of determinant 1 that moves the self-dual vector e1 ^ e2.
"""

def require(c, msg):
    if not c:
        raise ArithmeticError(msg)

# 1. Gaussian labels. An element x is a unit mod M iff N(x) is prime to M.
#    Its label is trivial iff x is congruent to a global unit mod M.
from math import gcd
M = 11
def norm(a, b): return a*a + b*b
def is_unit_mod(a, b): return gcd(norm(a, b), M) == 1
def trivial_label(a, b):
    return any((a - u) % M == 0 and (b - v) % M == 0
               for u, v in ((1, 0), (-1, 0), (0, 1), (0, -1)))
def label_is_one(a, b):  # the Phase 23 convention: 1 off the units
    return (not is_unit_mod(a, b)) or trivial_label(a, b)
I, J = (11, 0), (2, 1)
IJ = (I[0]*J[0] - I[1]*J[1], I[0]*J[1] + I[1]*J[0])
require(label_is_one(*I) and label_is_one(*IJ), 'L(I) = L(IJ) = 1')
require(is_unit_mod(*J) and not label_is_one(*J), 'L(J) != 1')
print('M = 11: L(11) = L(11(2+i)) = 1 but L(2+i) != 1, so L(IJ) != L(I) L(J)')

# 2. Z/4 self-duality.
q = 4
G = [[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]
fst, snd = [0,0,0,1,1,2], [1,2,3,2,3,3]
def mm(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) % q for j in range(len(B[0]))]
            for i in range(len(A))]
def C(X):
    return [[(X[fst[p]][fst[r]]*X[snd[p]][snd[r]] - X[fst[p]][snd[r]]*X[snd[p]][fst[r]]) % q
             for r in range(6)] for p in range(6)]
signs = [1, -1, 1, 1, -1, 1]
H = [[signs[i] % q if i + j == 5 else 0 for j in range(6)] for i in range(6)]
S = mm(C(G), H)
U = [[3,0,0,0],[0,1,0,0],[0,0,3,0],[0,0,0,1]]
Ut = [list(r) for r in zip(*U)]
I6 = [[int(i == j) for j in range(6)] for i in range(6)]
require(mm(mm(Ut, G), U) == G and (3*1*3*1) % q == 1, 'U in SO(G)(Z/4)')
D = [[(C(U)[i][j] - I6[i][j]) % q for j in range(6)] for i in range(6)]
P = [[(I6[i][j] + S[i][j]) % q for j in range(6)] for i in range(6)]
require(all(x == 0 for r in mm(D, P) for x in r), 'predicate holds')
e12 = [[1],[0],[0],[0],[0],[0]]
require(mm(S, e12) == e12, 'e1 ^ e2 is self-dual')
require(mm(C(U), e12) == [[3],[0],[0],[0],[0],[0]], 'C(U) e12 = 3 e12')
print('Z/4: U = diag(3,1,3,1) satisfies (C U - 1)(1 + S) = 0 yet C(U)(e1^e2) = 3 e1^e2')
