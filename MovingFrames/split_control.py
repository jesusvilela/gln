"""Phase 61 control, exhaustive over F_3, independent of the Lean proof. For
G = I_3, I_4, diag(1,1,1,-1): enumerate O(G), then the O- and SO-orbits of
every nilpotent G-skew N by conjugating with every group element. No
external packages."""
import itertools
q = 3
def det(A):
    if len(A) == 1: return A[0][0]
    return sum((-1) ** j * A[0][j] * det([r[:j] + r[j + 1:] for r in A[1:]]) for j in range(len(A)) if A[0][j])
split = []
for D in ((1, 1, 1), (1, 1, 1, 1), (1, 1, 1, -1)):
    n = len(D); R = range(n)
    mm = lambda A, B: tuple(tuple(sum(A[i][k] * B[k][j] for k in R) % q for j in R) for i in R)
    f = lambda x, y: sum(d * a * b for d, a, b in zip(D, x, y)) % q
    V = list(itertools.product(range(q), repeat=n)); O = []
    def ext(c):
        if len(c) == n: O.append(tuple(zip(*c))); return
        for v in V:
            if f(v, v) == D[len(c)] % q and all(f(u, v) == 0 for u in c): ext(c + [v])
    ext([])
    # inverse of X is G^-1 X^T G, with G = D = G^-1
    grp = [(X, tuple(tuple(D[i] * X[j][i] * D[j] % q for j in R) for i in R), det([tuple(r) for r in X]) % q == 1) for X in O]
    P = list(itertools.combinations(R, 2)); left = set()
    for e in itertools.product(range(q), repeat=len(P)):
        A = [[0] * n for _ in R]
        for (i, j), x in zip(P, e): A[i][j] = D[i] * x % q; A[j][i] = -D[j] * x % q
        N = tuple(map(tuple, A)); M = mm(mm(N, N), mm(N, N))
        if not any(map(any, M)): left.add(N)
    while left:
        N = min(left); o, so = set(), set()
        for X, Y, plus in grp:
            C = mm(mm(X, N), Y); o.add(C)
            if plus: so.add(C)
        sq = mm(N, N); typ = 'zero' if not any(map(any, N)) else 'N^2=0' if not any(map(any, sq)) else 'N^2!=0'
        assert len(o) in (len(so), 2 * len(so)); left -= o
        if len(o) != len(so): split.append((D, typ))
        print(f'G = diag{D}, {typ}: O-orbit {len(o)}, SO-orbit {len(so)}')
assert split and all(s == ((1, 1, 1, 1), 'N^2=0') for s in split)
