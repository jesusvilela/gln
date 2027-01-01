"""Phase 35 control: the Lagrangian sign of [2,...,2] nilpotents, over F_103
with a fresh seed. N1 = [[0, J], [0, 0]] with J = [[0, 1], [-1, 0]] in blocks.
For 2n = 4 and 8, check on N1 and on random conjugates:
* N1 is in so(G), N1^2 = 0, with Jordan type [2]^n;
* S C(N) = +C(N) for 100 random SO-conjugates and S C(N) = -C(N) for 100
  random conjugates of determinant -1.
No external packages."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import very_even_census as V

V.p = p = 103
random.seed(103103)
V.random.seed(103103)

def sign_of(comp, S, M):
    C = comp(M)
    SC = V.mm(S, C)
    if SC == C:
        return +1
    if all((x + y) % p == 0 for r, s in zip(SC, C) for x, y in zip(r, s)):
        return -1
    return 0

for n in (2, 4):
    m = 2 * n
    G = [[int(j == (i + n) % m) for j in range(m)] for i in range(m)]
    half = n // 2
    Jm = [[0] * n for _ in range(n)]
    for k in range(half):
        Jm[k][half + k] = 1
        Jm[half + k][k] = p - 1
    N = [[0] * m for _ in range(m)]
    for i in range(n):
        for j in range(n):
            N[i][n + j] = Jm[i][j]
    V.require(V.is_lie(G, N) and V.mm(N, N) == [[0] * m for _ in range(m)], 'N1')
    V.require(V.jordan(N) == (2,) * n, 'Jordan type')
    comp, S = V.hodge(G, n)
    base = sign_of(comp, S, N)
    V.require(base == 1, f'sign of N1 at 2n={m}: {base}')
    seen = {1: set(), -1: set()}
    while min(len(seen[1]), len(seen[-1])) < 100:
        X = V.random_orthogonal(G, random.randrange(1, 9))
        d = 1 if V.det(X) == 1 else -1
        if len(seen[d]) >= 100:
            continue
        sg = sign_of(comp, S, V.mm(V.mm(X, N), V.inverse(X)))
        seen[d].add((len(seen[d]), sg))
    plus = {sg for _, sg in seen[1]}
    minus = {sg for _, sg in seen[-1]}
    V.require(plus == {1} and minus == {-1}, f'2n={m}: signs {plus} {minus}')
    print(f'2n={m}: S C(N) = +C(N) on 100 SO-conjugates, -C(N) on 100 det -1 conjugates')
