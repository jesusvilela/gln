"""Phase 49 control over F_137, seed 137137. For random partitions λ and
random P, N = P J_λ P^-1 is put through the construction of
`chains_step`: chains of N(W), lifted by one preimage each, plus a
complement of the tails inside W ∩ ker N. Checks: the chain family is a
basis, N^(len) v = 0 on each chain, and the sorted chain lengths equal λ.
This tests the construction, not the Lean proof. No external packages."""
import random
p = 137
random.seed(137137)

def rank(rows):
    M = [r[:] for r in rows]; rk = 0; n = len(M[0]) if M else 0
    for c in range(n):
        piv = next((i for i in range(rk, len(M)) if M[i][c] % p), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; inv = pow(M[rk][c], p - 2, p)
        M[rk] = [x * inv % p for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk

def apply(N, x): return [sum(a * b for a, b in zip(r, x)) % p for r in N]

def solve(A_cols, y):
    """find coefficients c with sum c_i A_cols[i] = y, or None."""
    n = len(y); m = len(A_cols)
    M = [[A_cols[j][i] for j in range(m)] + [y[i]] for i in range(n)]
    rk = 0; piv_cols = []
    for c in range(m):
        piv = next((i for i in range(rk, n) if M[i][c] % p), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; inv = pow(M[rk][c], p - 2, p)
        M[rk] = [x * inv % p for x in M[rk]]
        for i in range(n):
            if i != rk and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[rk])]
        piv_cols.append(c); rk += 1
    if any(M[i][m] % p for i in range(rk, n)): return None
    x = [0] * m
    for i, c in enumerate(piv_cols): x[c] = M[i][m]
    return x

def span_basis(vecs):
    out = []
    for v in vecs:
        if rank(out + [v]) > len(out): out.append(v)
    return out

def chains(N, W):
    """W: list of basis vectors of an N-stable subspace. Returns [(v, ell)]."""
    if not W: return []
    NW = span_basis([apply(N, w) for w in W])
    old = chains(N, NW)
    new = []
    tails = []
    for w, l in old:
        NWc = [apply(N, x) for x in W]
        c = solve(NWc, w)
        v = [sum(ci * x[k] for ci, x in zip(c, W)) % p for k in range(len(w))]
        new.append((v, l + 1))
        t = w
        for _ in range(l): t = apply(N, t)
        tails.append(t)
    n = len(W[0])
    kerW = []
    # basis of W ∩ ker N via nullspace of the map c -> N(sum c W)
    NWc = [apply(N, x) for x in W]
    m = len(W)
    # nullspace by brute elimination
    M = [[NWc[j][i] for j in range(m)] for i in range(n)]
    rk = 0; piv = []
    for c in range(m):
        r = next((i for i in range(rk, n) if M[i][c] % p), None)
        if r is None: continue
        M[rk], M[r] = M[r], M[rk]; inv = pow(M[rk][c], p - 2, p)
        M[rk] = [x * inv % p for x in M[rk]]
        for i in range(n):
            if i != rk and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[rk])]
        piv.append(c); rk += 1
    for free in [c for c in range(m) if c not in piv]:
        coeff = [0] * m; coeff[free] = 1
        for i, c in enumerate(piv): coeff[c] = (-M[i][free]) % p
        kerW.append([sum(ci * x[k] for ci, x in zip(coeff, W)) % p for k in range(n)])
    cur = tails[:]
    for k in kerW:
        if rank(cur + [k]) > len(cur):
            cur.append(k); new.append((k, 0))
    return new

def jordan(lam):
    n = sum(lam); J = [[0] * n for _ in range(n)]; o = 0
    for l in lam:
        for j in range(l - 1): J[o + j + 1][o + j] = 1
        o += l
    return J

def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) % p for j in range(len(B[0]))] for i in range(len(A))]
def inv(A):
    n = len(A); M = [r[:] + [int(i == j) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        r = next(i for i in range(c, n) if M[i][c] % p)
        M[c], M[r] = M[r], M[c]; iv = pow(M[c][c], p - 2, p); M[c] = [x * iv % p for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[c])]
    return [r[n:] for r in M]

trials = 0
for _ in range(60):
    lam = sorted([random.randint(1, 4) for _ in range(random.randint(1, 4))], reverse=True)
    n = sum(lam)
    while True:
        P = [[random.randrange(p) for _ in range(n)] for _ in range(n)]
        if rank(P) == n: break
    N = mm(mm(P, jordan(lam)), inv(P))
    E = [[int(i == j) for j in range(n)] for i in range(n)]
    ch = chains(N, E)
    fam = []
    for v, l in ch:
        x = v
        for _ in range(l + 1): fam.append(x); x = apply(N, x)
        assert not any(x), 'chain not killed'
    assert len(fam) == n and rank(fam) == n, 'not a basis'
    assert sorted([l + 1 for _, l in ch], reverse=True) == lam, (lam, ch)
    trials += 1
print(f'{trials}/60 random nilpotents: chain family is a basis, lengths = planted partition')
