"""Phase 54 control, exhaustive over F_3, independent of the Lean proof.
Enumerate sp(4) (3^10 matrices), keep the nilpotents, and close them into
Sp-orbits under the symplectic transvections, which generate Sp(4). Then
check over F_9 that the two [2,2] classes of F_3 fuse. No external packages."""
import itertools
q, n = 3, 4
R = range(n)
G = ((0, 0, 1, 0), (0, 0, 0, 1), (2, 0, 0, 0), (0, 2, 0, 0))
Gi = tuple(tuple(-x % q for x in r) for r in G)
def mm(A, B): return tuple(tuple(sum(A[i][k] * B[k][j] for k in R) % q for j in R) for i in R)
def T(A): return tuple(zip(*A))
assert mm(G, Gi) == tuple(tuple(int(i == j) for j in R) for i in R)
def rank(A):
    M = [list(r) for r in A]; rk = 0
    for c in R:
        pv = next((i for i in range(rk, n) if M[i][c]), None)
        if pv is None: continue
        M[rk], M[pv] = M[pv], M[rk]; iv = pow(M[rk][c], -1, q); M[rk] = [x * iv % q for x in M[rk]]
        for i in R:
            if i != rk and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % q for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
nil = {}
pairs = [(i, j) for i in R for j in range(i, n)]
for e in itertools.product(range(q), repeat=10):
    A = [[0] * n for _ in R]
    for (i, j), x in zip(pairs, e): A[i][j] = A[j][i] = x
    N = mm(Gi, A)                                   # G N symmetric
    N2 = mm(N, N)
    if any(map(any, mm(N2, N2))): continue
    nil[N] = (rank(N), rank(N2), rank(mm(N2, N)))
assert len(nil) == 3 ** 8, len(nil)
# transvections x -> x + c B(v, x) v
gens = []
for v in itertools.product(range(q), repeat=n):
    if any(v):
        w = [sum(v[i] * G[i][j] for i in R) % q for j in R]
        t, ti = (tuple(tuple((int(i == j) + s * v[i] * w[j]) % q for j in R) for i in R) for s in (1, -1))
        assert mm(mm(T(t), G), t) == G
        gens.append((t, ti))
name = {(0, 0, 0): '[1,1,1,1]', (1, 0, 0): '[2,1,1]', (2, 0, 0): '[2,2]', (3, 2, 1): '[4]'}
left = set(nil); orbs = {}
while left:
    N = next(iter(left)); orb = {N}; stack = [N]
    while stack:
        X = stack.pop()
        for g, h in gens:
            Y = mm(mm(g, X), h)
            if Y not in orb: orb.add(Y); stack.append(Y)
    assert len({nil[X] for X in orb}) == 1
    orbs.setdefault(name[nil[N]], []).append(len(orb)); left -= orb
for k in sorted(orbs): print(f'{k}: Sp(4, F_3)-orbits {sorted(orbs[k])}')
assert {k: len(v) for k, v in orbs.items()} == {'[1,1,1,1]': 1, '[2,1,1]': 2, '[2,2]': 2, '[4]': 2}

# F_9 = F_3[i]. N = [[0, A], [0, 0]] with A symmetric; P acts by A -> P A P^T.
F9 = list(itertools.product(range(3), repeat=2))
ad = lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)
ml = lambda x, y: ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)
def congruent(field):
    for a, b, c, d in itertools.product(field, repeat=4):   # P P^T = diag(1, -1)
        if (ad(ml(a, a), ml(b, b)) == (1, 0) and ad(ml(a, c), ml(b, d)) == (0, 0)
                and ad(ml(c, c), ml(d, d)) == (2, 0)): return True
    return False
assert not congruent([(x, 0) for x in range(3)]) and congruent(F9)
print('[2,2]: diag(1,1) and diag(1,-1) are not congruent over F_3 but are over F_9')
