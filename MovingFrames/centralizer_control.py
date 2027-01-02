"""Phase 52 control, exhaustive over F_5, independent of the Lean proof.
G = split form on F_5^4. Enumerate O(G) and all 5^6 skew matrices, keep the
nilpotents, split them into O-orbits, and for one representative of each
orbit test every element of O: does some isometry of determinant -1 commute
with it? Claimed: none exists exactly when all Jordan parts are even. No
external packages."""
import itertools
q, n = 5, 4
R = range(n)
G = [[int(c == (r + 2) % 4) for c in R] for r in R]
def mm(A, B): return tuple(tuple(sum(A[i][k] * B[k][j] for k in R) % q for j in R) for i in R)
def T(A): return tuple(zip(*A))
def form(x, y): return sum(x[i] * y[(i + 2) % 4] for i in R) % q
perms = [(p, (-1) ** sum(p[i] > p[j] for i in R for j in range(i + 1, n))) for p in itertools.permutations(R)]
def det(A): return sum(s * A[0][p[0]] * A[1][p[1]] * A[2][p[2]] * A[3][p[3]] for p, s in perms) % q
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
vecs = list(itertools.product(range(q), repeat=n))
bynorm = {c: [v for v in vecs if form(v, v) == c] for c in range(q)}
O = []
def extend(cols):
    k = len(cols)
    if k == n: O.append(T(cols)); return
    for v in bynorm[G[k][k]]:
        if all(form(cols[i], v) == G[i][k] for i in range(k)): extend(cols + [v])
extend([])
assert len(O) == 2 * q ** 2 * (q ** 2 - 1) ** 2, len(O)
O = [(X, mm(mm(G, T(X)), G), det(X)) for X in O]

nil = {}
pairs = list(itertools.combinations(R, 2))
for e in itertools.product(range(q), repeat=6):
    A = [[0] * n for _ in R]
    for (i, j), x in zip(pairs, e): A[i][j] = x; A[j][i] = -x % q
    N = mm(G, A); r = [rank(N)]; P = N
    for _ in range(3): P = mm(P, N); r.append(rank(P))
    if r[-1] == 0:
        rk = [n] + r + [0]
        mult = {d: rk[d - 1] - 2 * rk[d] + rk[d + 1] for d in range(1, 5)}
        nil[N] = tuple(d for d in (4, 3, 2, 1) for _ in range(mult[d]))
assert len(nil) == q ** 4
left = set(nil); seen = {}
while left:
    N = next(iter(left)); orb = set(); odd = False
    for X, Xi, d in O:
        Y = mm(mm(X, N), Xi); orb.add(Y)
        if d == q - 1 and Y == N: odd = True
    left -= orb
    parts = nil[N]; even = all(d % 2 == 0 for d in parts)
    assert odd == (not even), (parts, odd)
    print(f'{list(parts)}: O-orbit of {len(orb)}, det -1 in centralizer: {odd}')
    seen[parts] = seen.get(parts, 0) + 1
assert set(seen) == {(1, 1, 1, 1), (2, 2), (3, 1)}
