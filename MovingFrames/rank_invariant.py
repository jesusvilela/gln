"""P31 control: the rank of (C_4(1+N) - 1)(1 + S) on Lambda^4 as an
SO(8)-invariant, over F_109 with a fresh seed. Pre-registered in
PREREG-28-30.md before this script was run. No external packages."""
import random
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import very_even_census as V

V.p = 109
random.seed(109109)
V.random.seed(109109)
p, n = V.p, 4

def conj(X, N):
    return V.mm(V.mm(X, N), V.inverse(X))

def r_plus(comp, S, M):
    m = len(S)
    IS = [[(int(i == j) + S[i][j]) % p for j in range(m)] for i in range(m)]
    CU = comp([[(int(i == j) + M[i][j]) % p for j in range(2*n)] for i in range(2*n)])
    D = [[(CU[i][j] - int(i == j)) % p for j in range(m)] for i in range(m)]
    return V.rank(V.mm(D, IS))

def sample(B, want_det, count):
    out = []
    while len(out) < count:
        X = V.random_orthogonal(B, random.randrange(1, 9))
        if V.det(X) == want_det % p:
            out.append(X)
    return out

for lam in (l for l in V.partitions(2*n) if V.orthogonal(l)):
    B, N, where = V.build(lam)
    comp, S = V.hodge(B, n)
    V.require(V.mm(S, S) == V.eye(len(S)), f'S^2 = 1 for {lam}')
    base = r_plus(comp, S, N)
    count = 100 if V.very_even(lam) else 10
    plus = {r_plus(comp, S, conj(X, N)) for X in sample(B, 1, count)}
    minus = {r_plus(comp, S, conj(X, N)) for X in sample(B, -1, count)}
    if V.very_even(lam):
        V.require(plus == {base}, f'{lam}: r+ not constant on SO-orbit: {plus}')
        V.require(len(minus) == 1 and minus != plus, f'{lam}: det -1 component {minus}')
        print(f'{lam}: r+ = {base} on 100 SO-conjugates, {next(iter(minus))} on 100 det -1 conjugates')
    else:
        V.require(plus == minus == {base}, f'{lam}: control failed {plus} {minus}')
        print(f'{lam}: r+ = {base} on both components (control, 10 + 10 samples)')
