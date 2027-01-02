"""Phase 51 control, exhaustive over F_3, independent of the Lean proof.
G = split form on F_3^4. Enumerate O(G) by brute force over column choices,
enumerate all 3^6 skew matrices, keep the nilpotents, and compute O- and
SO-orbits directly. [2,2] must be one O-orbit and two SO-orbits; [3,1] is
one GL-class but must be two O-orbits over this non-closed field. No
external packages."""
import itertools
q, n = 3, 4
G = [[int(c == (r + 2) % 4) for c in range(4)] for r in range(4)]
R = range(n)
def mm(A, B): return tuple(tuple(sum(A[i][k] * B[k][j] for k in R) % q for j in R) for i in R)
def T(A): return tuple(zip(*A))
def form(x, y): return sum(x[i] * y[(i + 2) % 4] for i in R) % q
def det(A):
    s = 0
    for p in itertools.permutations(R):
        t = (-1) ** sum(p[i] > p[j] for i in R for j in range(i + 1, n))
        for i in R: t *= A[i][p[i]]
        s += t
    return s % q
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
O = []
def extend(cols):
    k = len(cols)
    if k == n: O.append(T(cols)); return
    for v in vecs:
        if form(v, v) == G[k][k] and all(form(cols[i], v) == G[i][k] for i in range(k)):
            extend(cols + [v])
extend([])
SO = [X for X in O if det(X) == 1]
assert len(O) == 2 * len(SO) == 1152, (len(O), len(SO))   # |O4+(3)| = 2 q^2 (q^2-1)^2
inv = {X: mm(mm(G, T(X)), G) for X in O}

nil = {}
pairs = list(itertools.combinations(R, 2))
for e in itertools.product(range(q), repeat=6):
    A = [[0] * n for _ in R]
    for (i, j), x in zip(pairs, e): A[i][j] = x; A[j][i] = -x % q
    N = mm(G, A)                                       # G N antisymmetric
    N2 = mm(N, N); N3 = mm(N2, N)
    if rank(mm(N3, N)) == 0: nil[N] = (rank(N), rank(N2), rank(N3))
name = {(0, 0, 0): '[1,1,1,1]', (2, 0, 0): '[2,2]', (2, 1, 0): '[3,1]'}
def orbits(S, group):
    S = set(S); out = []
    while S:
        N = next(iter(S)); o = {mm(mm(X, N), inv[X]) for X in group}
        out.append(len(o)); S -= o
    return sorted(out)
res = {}
for pr in sorted(set(nil.values())):
    S = [N for N in nil if nil[N] == pr]
    res[name[pr]] = (orbits(S, O), orbits(S, SO))
    print(f'{name[pr]}: {len(S)} elements, O-orbits {res[name[pr]][0]}, SO-orbits {res[name[pr]][1]}')
assert len(nil) == 3 ** 4                              # q^(number of roots)
assert list(map(len, res['[2,2]'])) == [1, 2]
assert len(res['[3,1]'][0]) == 2
