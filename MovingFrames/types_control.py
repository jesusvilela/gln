"""Phase 57 control, exhaustive over F_3, independent of the Lean proof.
Enumerate so(G) and sp(G) for small G, keep the nilpotents and list their
Jordan types, read from ranks of powers. No external packages."""
import itertools
q = 3
def types(G, eps):
    n = len(G); R = range(n)
    mm = lambda A, B: [[sum(A[i][k] * B[k][j] for k in R) % q for j in R] for i in R]
    def rank(A):
        M = [list(r) for r in A]; rk = 0
        for c in R:
            pv = next((i for i in range(rk, n) if M[i][c]), None)
            if pv is None: continue
            M[rk], M[pv] = M[pv], M[rk]; iv = pow(M[rk][c], -1, q); M[rk] = [x * iv % q for x in M[rk]]
            for i in range(rk + 1, n):
                f = M[i][c]
                if f: M[i] = [(a - f * b) % q for a, b in zip(M[i], M[rk])]
            rk += 1
        return rk
    Gi = [[G[j][i] for j in R] for i in R]              # G is a signed permutation matrix
    assert mm(G, Gi) == [[int(i == j) for j in R] for i in R]
    pairs = [(i, j) for i in R for j in range(i + (eps == 1), n)]
    found = {}
    for e in itertools.product(range(q), repeat=len(pairs)):
        S = [[0] * n for _ in R]                        # S = G N, with S^T = -eps S
        for (i, j), x in zip(pairs, e): S[i][j] = x; S[j][i] = -eps * x % q
        N = mm(Gi, S); r = [n]; P = N
        while r[-1] and len(r) <= n: r.append(rank(P)); P = mm(P, N)
        if r[-1]: continue
        r += [0, 0]
        t = tuple(d for d in range(len(r) - 2, 0, -1) for _ in range(r[d - 1] - 2 * r[d] + r[d + 1]))
        found[t] = found.get(t, 0) + 1
    return found
diag = lambda *D: [[D[i] % q if i == j else 0 for j in range(len(D))] for i in range(len(D))]
J = [[0, 0, 1, 0], [0, 0, 0, 1], [2, 0, 0, 0], [0, 2, 0, 0]]
for name, G, eps, want in (
        ('so(3)', diag(1, 1, 1), 1, {(3,), (1, 1, 1)}),
        ('so(4) split', diag(1, 1, 1, 1), 1, {(3, 1), (2, 2), (1,) * 4}),
        ('so(4) non-split', diag(1, 1, 1, -1), 1, {(3, 1), (1,) * 4}),
        ('so(5)', diag(1, 1, 1, 1, 1), 1, {(5,), (3, 1, 1), (2, 2, 1), (1,) * 5}),
        ('sp(4)', J, -1, {(4,), (2, 2), (2, 1, 1), (1,) * 4})):
    f = types(G, eps); assert set(f) == want, (name, f)
    print(f'{name}: {sum(f.values())} nilpotents, types', ', '.join(f'{list(t)}:{c}' for t, c in sorted(f.items(), reverse=True)))
