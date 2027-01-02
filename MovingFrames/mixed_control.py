"""Phase 44 control over F_127, fresh seed 127127. N = Nb(diag(Aq, 0), diag(Bq, J))
as in Phase44.lean. Checks, for (k, j) in (1,1), (1,2), (2,1):
* N in so(split) with Jordan type [4]^(2k) + [2]^(2j) (measured, not in Lean);
* L(N) = low, the span of the first n basis vectors;
* for (1,1): the family parity of L(Y N Y^-1) against low equals det Y for
  40 random orthogonal Y. No external packages."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import very_even_census as V

V.p = p = 127
random.seed(127127)
V.random.seed(127127)

def rref(vs):
    rows, out = [list(v) for v in vs], []
    for col in range(len(rows[0]) if rows else 0):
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

def kernel(M):
    dim = len(M[0]); R = rref(M)
    piv = [next(j for j, x in enumerate(r) if x) for r in R]
    out = []
    for f in (c for c in range(dim) if c not in piv):
        v = [0] * dim; v[f] = 1
        for r, pc in zip(R, piv):
            v[pc] = (-r[f]) % p
        out.append(v)
    return out

def intersect(U, W):
    if not U or not W:
        return []
    sol = kernel(V.transpose(U + [[(-x) % p for x in w] for w in W]))
    return rref([[sum(s[i] * U[i][c] for i in range(len(U))) % p for c in range(len(U[0]))]
                 for s in sol])

def L_of(N):
    vs, P = [], V.eye(len(N))
    for _ in range(1, len(N)):
        P = V.mm(P, N)
        vs += intersect(rref(V.transpose(P)), kernel(P))
    return rref(vs)

def blocks(A, B, C, D):
    return [ra + rb for ra, rb in zip(A, B)] + [rc + rd for rc, rd in zip(C, D)]
def Z(r, c=None): return [[0] * (r if c is None else c) for _ in range(r)]
def J(m):
    h = m // 2
    return blocks(Z(h), V.eye(h), [[(p - 1) * (a == b) for b in range(h)] for a in range(h)], Z(h))
def diag(X, Y): return blocks(X, Z(len(X), len(Y)), Z(len(Y), len(X)), Y)

def witness(k, j):
    m = 2 * k
    Aq = blocks(Z(m), V.eye(m), Z(m), Z(m)); Bq = blocks(Z(m), Z(m), Z(m), J(m))
    A, B = diag(Aq, Z(2 * j)), diag(Bq, J(2 * j)); n = len(A)
    N = blocks(A, B, Z(n), [[(-x) % p for x in r] for r in zip(*A)])
    G = [[int(c == (r + n) % (2 * n)) for c in range(2 * n)] for r in range(2 * n)]
    return n, G, N

def main():
    for k, j in ((1, 1), (1, 2), (2, 1)):
        n, G, N = witness(k, j)
        V.require(V.is_lie(G, N), 'lie')
        V.require(V.jordan(N) == tuple([4] * (2 * k) + [2] * (2 * j)), f'type {V.jordan(N)}')
        low = rref([[int(c == r) for c in range(2 * n)] for r in range(n)])
        V.require(L_of(N) == low, f'L(N) = low at {(k, j)}')
        print(f'(k, j) = {(k, j)}: type {V.jordan(N)}, L(N) = low')

    n, G, N = witness(1, 1)
    low = L_of(N)
    ok = 0
    for _ in range(40):
        Y = V.random_orthogonal(G, random.randrange(1, 9))
        d = 1 if V.det(Y) == 1 else -1
        par = 1 if (len(intersect(L_of(V.mm(V.mm(Y, N), V.inverse(Y))), low)) - n) % 2 == 0 else -1
        ok += par == d
    V.require(ok == 40, f'parity {ok}/40')
    print('(1, 1): family parity = det Y on 40/40 random conjugates')

if __name__ == '__main__':
    main()
