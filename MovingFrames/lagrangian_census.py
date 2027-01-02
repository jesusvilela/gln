"""Phase 38 (measured). The canonical Lagrangian L(N) = sum_i (im N^i ∩ ker N^i)
of a nilpotent N in so(B), over F_113, seed 113113. See PREREG-38.md.
P49: isotropic of dimension n for every very even class of 2n in {8, 12, 16}.
P50: the family parity of L(Y N Y^-1) against L(N) equals det Y, for 40
random orthogonal Y per class.
P51: dim L(N) < n for every orthogonal, non-very-even class of 8 and 12.
No external packages."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import very_even_census as V

V.p = p = 113
random.seed(113113)
V.random.seed(113113)

def rref_rows(vs):
    """Row-reduced basis (list of vectors) of span(vs)."""
    rows = [list(v) for v in vs]
    out, col = [], 0
    dim = len(rows[0]) if rows else 0
    for col in range(dim):
        piv = next((r for r in rows if r[col] % p), None)
        if piv is None:
            continue
        rows.remove(piv)
        inv = pow(piv[col], p - 2, p)
        piv = [x * inv % p for x in piv]
        rows = [[(x - r[col] * y) % p for x, y in zip(r, piv)] for r in rows]
        out = [[(x - r[col] * y) % p for x, y in zip(r, piv)] for r in out]
        out.append(piv)
    return out

def image(M):
    return rref_rows(V.transpose(M))

def kernel(M):
    dim = len(M[0])
    R = rref_rows(M)
    pivots = [next(j for j, x in enumerate(r) if x) for r in R]
    basis = []
    for f in (j for j in range(dim) if j not in pivots):
        v = [0] * dim
        v[f] = 1
        for r, pc in zip(R, pivots):
            v[pc] = (-r[f]) % p
        basis.append(v)
    return basis

def intersect(U, W):
    if not U or not W:
        return []
    # solve sum a_i u_i = sum b_j w_j
    M = V.transpose(U + [[(-x) % p for x in w] for w in W])
    sol = kernel(M)
    return rref_rows([[sum(s[i] * U[i][k] for i in range(len(U))) % p
                       for k in range(len(U[0]))] for s in sol])

def mpow(N, i):
    R = V.eye(len(N))
    for _ in range(i):
        R = V.mm(R, N)
    return R

def L_of(N):
    vs = []
    for i in range(1, len(N)):
        P = mpow(N, i)
        vs += intersect(image(P), kernel(P))
    return rref_rows(vs) if vs else []

def isotropic(B, L):
    return all(sum(u[i] * B[i][j] * w[j] for i in range(len(B)) for j in range(len(B))) % p == 0
               for u in L for w in L)

for two_n in (8, 12, 16):
    n = two_n // 2
    for lam in V.partitions(two_n):
        if not V.orthogonal(lam):
            continue
        B, N, _ = V.build(lam)
        L = L_of(N)
        if V.very_even(lam):
            V.require(len(L) == n and isotropic(B, L), f'P49 {lam}: dim {len(L)}')
            agree = 0
            for _ in range(40):
                Y = V.random_orthogonal(B, random.randrange(1, 9))
                d = 1 if V.det(Y) == 1 else -1
                M = V.mm(V.mm(Y, N), V.inverse(Y))
                par = 1 if (len(intersect(L_of(M), L)) - n) % 2 == 0 else -1
                agree += par == d
            V.require(agree == 40, f'P50 {lam}: {agree}/40')
            print(f'{two_n}: very even {lam}: L Lagrangian, parity = det on 40/40')
        elif two_n <= 12:
            V.require(len(L) < n, f'P51 {lam}: dim {len(L)}')
    if two_n <= 12:
        print(f'{two_n}: every orthogonal non-very-even class has dim L < {n}')
