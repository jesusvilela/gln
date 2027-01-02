"""Phase 50 control, independent of the Lean proof and of Jordan bases.
Enumerate every nilpotent n x n matrix over F_q, split the set into
GL_n(F_q)-orbits by closure under conjugation by elementary generators, and
compare the orbits with the classes of equal (rank N^m)_m. Exhaustive, no
seed, no external packages."""
import itertools

def mm(A, B, n, q):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) % q for j in range(n)) for i in range(n))

def rank(A, n, q):
    M = [list(r) for r in A]; rk = 0
    for c in range(n):
        piv = next((i for i in range(rk, n) if M[i][c]), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; iv = pow(M[rk][c], -1, q)
        M[rk] = [x * iv % q for x in M[rk]]
        for i in range(n):
            if i != rk and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % q for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk

def generators(n, q):
    """Transvections and one-entry diagonal matrices, with inverses."""
    I = [[int(i == j) for j in range(n)] for i in range(n)]
    out = []
    for i in range(n):
        for j in range(n):
            vals = [(1, q - 1)] if i != j else [(a, pow(a, -1, q)) for a in range(2, q)]
            for a, b in vals:
                g = [r[:] for r in I]; h = [r[:] for r in I]
                g[i][j] = a; h[i][j] = b
                out.append((tuple(map(tuple, g)), tuple(map(tuple, h))))
    return out

for n, q, parts in ((3, 2, 3), (3, 3, 3), (4, 2, 5)):
    nil = {}
    for e in itertools.product(range(q), repeat=n * n):
        N = tuple(tuple(e[n * i:n * i + n]) for i in range(n))
        if sum(N[i][i] for i in range(n)) % q: continue
        prof = []; P = N
        for _ in range(n):
            prof.append(rank(P, n, q)); P = mm(P, N, n, q)
        if prof[-1] == 0: nil[N] = tuple(prof)
    assert len(nil) == q ** (n * n - n), (n, q, len(nil))
    gens = generators(n, q); seen = set(); orbits = []
    for N in nil:
        if N in seen: continue
        orb = {N}; stack = [N]
        while stack:
            X = stack.pop()
            for g, h in gens:
                Y = mm(mm(g, X, n, q), h, n, q)
                if Y not in orb: orb.add(Y); stack.append(Y)
        seen |= orb; orbits.append(orb)
    profs = [{nil[X] for X in o} for o in orbits]
    assert all(len(s) == 1 for s in profs), 'profile not constant on an orbit'
    assert len({next(iter(s)) for s in profs}) == len(orbits) == parts, (n, q, len(orbits))
    print(f'n={n}, q={q}: {len(nil)} nilpotents, {len(orbits)} orbits = profile classes, '
          f'sizes {sorted(map(len, orbits))}')
