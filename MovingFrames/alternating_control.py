"""Phase 62 control, exhaustive, independent of the Lean proof. Ranks of all
alternating matrices over F_2 (n <= 5) and F_3 (n <= 4), determinants of all
3 x 3 alternating matrices over Z/4, and the characteristic 2 negative. No
external packages."""
import itertools
def alt(n, q):
    P = list(itertools.combinations(range(n), 2))
    for e in itertools.product(range(q), repeat=len(P)):
        A = [[0] * n for _ in range(n)]
        for (i, j), x in zip(P, e): A[i][j] = x; A[j][i] = -x % q
        yield A
def rank(A, q):
    M = [list(r) for r in A]; n = len(M); rk = 0
    for c in range(n):
        pv = next((i for i in range(rk, n) if M[i][c] % q), None)
        if pv is None: continue
        M[rk], M[pv] = M[pv], M[rk]; v = pow(M[rk][c], -1, q)
        for i in range(rk + 1, n):
            f = M[i][c] * v % q; M[i] = [(a - f * b) % q for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
for q, top in ((2, 5), (3, 4)):
    c = {}
    for n in range(1, top + 1):
        for A in alt(n, q): r = rank(A, q); c[r] = c.get(r, 0) + 1
    assert all(r % 2 == 0 for r in c)
    print(f'F_{q}, n <= {top}: {sum(c.values())} alternating matrices, ranks {dict(sorted(c.items()))}')
det3 = lambda A: sum(A[0][i] * (A[1][(i + 1) % 3] * A[2][(i + 2) % 3] - A[1][(i + 2) % 3] * A[2][(i + 1) % 3]) for i in range(3))
assert all(det3(A) % 4 == 0 for A in alt(3, 4))
assert (-1) % 2 == 1 and rank([[1]], 2) == 1
print('Z/4, n = 3: all determinants 0; over F_2 the matrix [1] is skew with rank 1')
