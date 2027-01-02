"""Phase 55 control, exhaustive over F_3, independent of the Lean proof.
For G = I_3, I_4 and diag(1,1,1,-1): enumerate O(G) and every nilpotent N
with N^T G + G N = 0. Compare 'every X in O(G) commuting with N has det 1'
with the kernel identity 2 k_d = k_(d-1) + k_(d+1) for all odd d. No
external packages."""
import itertools
q = 3
def run(D):
    n = len(D); R = range(n)
    mm = lambda A, B: tuple(tuple(sum(A[i][k] * B[k][j] for k in R) % q for j in R) for i in R)
    form = lambda x, y: sum(D[i] * x[i] * y[i] for i in R) % q
    def elim(A):
        M = [list(r) for r in A]; rk = 0; det = 1
        for c in R:
            pv = next((i for i in range(rk, n) if M[i][c]), None)
            if pv is None: det = 0; continue
            if pv != rk: M[rk], M[pv] = M[pv], M[rk]; det = -det
            det = det * M[rk][c] % q; iv = pow(M[rk][c], -1, q); M[rk] = [x * iv % q for x in M[rk]]
            for i in R:
                if i != rk and M[i][c]:
                    f = M[i][c]; M[i] = [(a - f * b) % q for a, b in zip(M[i], M[rk])]
            rk += 1
        return rk, det % q
    vecs = list(itertools.product(range(q), repeat=n)); O = []
    def extend(cols):
        k = len(cols)
        if k == n: O.append(tuple(zip(*cols))); return
        for v in vecs:
            if form(v, v) == D[k] % q and all(form(c, v) == 0 for c in cols): extend(cols + [v])
    extend([])
    minus = [X for X in O if elim(X)[1] == q - 1]
    assert 2 * len(minus) == len(O)
    pairs = list(itertools.combinations(R, 2)); nil = holds = 0
    for e in itertools.product(range(q), repeat=len(pairs)):
        A = [[0] * n for _ in R]
        for (i, j), x in zip(pairs, e): A[i][j] = D[i] * x % q; A[j][i] = -D[j] * x % q
        N = tuple(map(tuple, A)); P = tuple(tuple(int(i == j) for j in R) for i in R); ker = []
        for _ in range(n + 3): ker.append(n - elim(P)[0]); P = mm(P, N)
        if ker[n] < n: continue
        nil += 1
        left = all(mm(X, N) != mm(N, X) for X in minus)
        right = all(2 * ker[d] == ker[d - 1] + ker[d + 1] for d in range(1, n + 2, 2))
        assert left == right, (D, N)
        holds += left
    print(f'G = diag{D}: |O| = {len(O)}, {nil} nilpotents, sides agree on all, true for {holds}')
    return holds
assert [run(D) > 0 for D in ((1, 1, 1), (1, 1, 1, 1), (1, 1, 1, -1))] == [False, True, False]
