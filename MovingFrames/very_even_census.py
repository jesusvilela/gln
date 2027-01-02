"""Phase 30 control: nilpotent classes of so(2n) for 2n = 4, 6, 8 over F_101.

Each orthogonal partition gets a standard nilpotent on an orthogonal sum of
blocks. Even parts come in hyperbolic pairs W + W*. Odd parts are single
blocks with B(v_i, v_j) = (-1)^i [i + j = s - 1]. Since -1 is a square mod
101, every such form of even dimension is split.

* Odd part present: c = -1 on one odd block, 1 elsewhere, is checked to be
  orthogonal, of determinant -1, and to commute with N.
* Very even: P swaps w_0 and f_0 in one hyperbolic pair. The Phase 26 test
  (C_n(1+N) - 1)(1 + S) = 0 is computed on Lambda^n for N and P N P.
* Measured: S^2 = 1 and C(X) S = det X . S C(X) for random orthogonal X.
No external packages.
"""
import random
from itertools import combinations

p = 101
random.seed(20270101)

def mm(A, B):
    Bt = list(zip(*B))
    return [[sum(a*b for a, b in zip(r, c)) % p for c in Bt] for r in A]

def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]

def det(A):
    M = [r[:] for r in A]
    n, d = len(M), 1
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] % p), None)
        if piv is None:
            return 0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d = d * M[c][c] % p
        iv = pow(M[c][c], p-2, p)
        for i in range(c+1, n):
            f = M[i][c] * iv % p
            if f:
                M[i] = [(x - f*y) % p for x, y in zip(M[i], M[c])]
    return d % p

def inverse(A):
    n = len(A)
    M = [r[:] + e for r, e in zip(A, eye(n))]
    for c in range(n):
        piv = next(i for i in range(c, n) if M[i][c] % p)
        M[c], M[piv] = M[piv], M[c]
        iv = pow(M[c][c], p-2, p)
        M[c] = [x*iv % p for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f*y) % p for x, y in zip(M[i], M[c])]
    return [r[n:] for r in M]

def require(c, msg):
    if not c:
        raise ArithmeticError(msg)

def partitions(m, top=None):
    top = m if top is None else top
    if m == 0:
        yield ()
        return
    for k in range(min(m, top), 0, -1):
        for rest in partitions(m - k, k):
            yield (k,) + rest

def orthogonal(lam):
    return all(lam.count(a) % 2 == 0 for a in set(lam) if a % 2 == 0)

def very_even(lam):
    return all(a % 2 == 0 and lam.count(a) % 2 == 0 for a in lam)

def build(lam):
    """Gram matrix B, nilpotent N, list of blocks (kind, indices)."""
    blocks, rest = [], list(lam)
    for a in sorted(set(lam), reverse=True):
        if a % 2 == 0:
            for _ in range(lam.count(a) // 2):
                blocks.append(('pair', a))
        else:
            for _ in range(lam.count(a)):
                blocks.append(('odd', a))
    dim = sum(2*a if k == 'pair' else a for k, a in blocks)
    B = [[0]*dim for _ in range(dim)]
    N = [[0]*dim for _ in range(dim)]
    pos, where = 0, []
    for kind, s in blocks:
        if kind == 'pair':
            w, f = list(range(pos, pos+s)), list(range(pos+s, pos+2*s))
            for i in range(s):
                B[w[i]][f[i]] = B[f[i]][w[i]] = 1
                if i+1 < s:
                    N[w[i+1]][w[i]] = 1          # N w_i = w_{i+1}
                if i >= 1:
                    N[f[i-1]][f[i]] = p - 1      # N f_i = -f_{i-1}
            where.append((kind, w, f))
            pos += 2*s
        else:
            v = list(range(pos, pos+s))
            for i in range(s):
                B[v[i]][v[s-1-i]] = (-1)**i % p
                if i+1 < s:
                    N[v[i+1]][v[i]] = 1
            where.append((kind, v, None))
            pos += s
    return B, N, where

def transpose(A):
    return [list(r) for r in zip(*A)]

def is_lie(B, N):
    L, R = mm(transpose(N), B), mm(B, N)
    return all((x + y) % p == 0 for r, s in zip(L, R) for x, y in zip(r, s))

def jordan(N):
    """Partition from ranks of powers, as in Phase 08."""
    dim, ranks, M = len(N), [len(N)], eye(len(N))
    while ranks[-1]:
        M = mm(M, N)
        ranks.append(rank(M))
    d = [dim - r for r in ranks]
    inc = [d[i+1] - d[i] for i in range(len(d)-1)] + [0]
    lam = []
    for m in range(len(inc)-1):
        lam += [m+1] * (inc[m] - inc[m+1])
    return tuple(sorted(lam, reverse=True))

def rank(A):
    M = [r[:] for r in A]
    r = 0
    for c in range(len(M[0])):
        piv = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        iv = pow(M[r][c], p-2, p)
        M[r] = [x*iv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f*y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r

def hodge(B, n):
    subs = list(combinations(range(2*n), n))
    def comp(X):
        return [[det([[X[i][j] for j in t] for i in s]) for t in subs] for s in subs]
    def sgn(s, t):
        perm = list(s) + list(t)
        if len(set(perm)) < 2*n:
            return 0
        inv = sum(1 for i in range(2*n) for j in range(i+1, 2*n) if perm[i] > perm[j])
        return (-1)**inv % p
    H = [[sgn(s, t) for t in subs] for s in subs]
    return comp, mm(inverse(comp(B)), H)

def random_orthogonal(B, k):
    dim, X = len(B), eye(len(B))
    for _ in range(k):
        while True:
            v = [random.randrange(p) for _ in range(dim)]
            q = sum(v[i]*B[i][j]*v[j] for i in range(dim) for j in range(dim)) % p
            if q:
                break
        c = 2 * pow(q, p-2, p) % p
        Bv = [sum(B[i][j]*v[j] for j in range(dim)) % p for i in range(dim)]
        R = [[(int(i == j) - c*v[i]*Bv[j]) % p for j in range(dim)] for i in range(dim)]
        X = mm(R, X)
    return X

def main():
    for n, samples in ((2, 100), (3, 0), (4, 200)):
        lams = [l for l in partitions(2*n) if orthogonal(l)]
        ve = [l for l in lams if very_even(l)]
        print(f'2n={2*n}: {len(lams)} orthogonal partitions, very even: {ve}')
        for lam in lams:
            B, N, where = build(lam)
            require(is_lie(B, N) and jordan(N) == lam, f'construction {lam}')
            require(det(B) in (1, p-1), 'form')
            if not very_even(lam):
                kind, v, _ = next(b for b in where if b[0] == 'odd')
                c = eye(len(B))
                for i in v:
                    c[i][i] = p - 1
                require(mm(mm(transpose(c), B), c) == [[x % p for x in r] for r in B], 'c orthogonal')
                require(det(c) == p - 1 and mm(c, N) == mm(N, c), f'c stabilizer {lam}')
        if ve or samples:
            comp, S = hodge(build(ve[0] if ve else lams[0])[0], n)
        for lam in ve:
            B, N, where = build(lam)
            comp, S = hodge(B, n)
            m = len(S)
            require(mm(S, S) == eye(m), f'S^2 = 1 for {lam}')
            _, w, f = next(b for b in where if b[0] == 'pair')
            P = eye(2*n)
            P[w[0]][w[0]] = P[f[0]][f[0]] = 0
            P[w[0]][f[0]] = P[f[0]][w[0]] = 1
            require(mm(mm(transpose(P), B), P) == B and det(P) == p - 1, 'P')
            N2 = mm(mm(P, N), P)
            require(is_lie(B, N2) and jordan(N2) == lam, 'P N P')
            IS = [[(int(i == j) + S[i][j]) % p for j in range(m)] for i in range(m)]
            def test(M):
                CU = comp([[(int(i == j) + M[i][j]) % p for j in range(2*n)] for i in range(2*n)])
                D = [[(CU[i][j] - int(i == j)) % p for j in range(m)] for i in range(m)]
                T = mm(D, IS)
                return all(x == 0 for r in T for x in r), rank(T)
            t1, t2 = test(N), test(N2)
            print(f'  {lam}: test on N = {t1[0]} (rank {t1[1]}), on PNP = {t2[0]} (rank {t2[1]})')
            for _ in range(samples):
                X = random_orthogonal(B, random.randrange(1, 9))
                CX, d = comp(X), det(X)
                L, R = mm(CX, S), mm(S, CX)
                require(all((x - d*y) % p == 0 for r, s in zip(L, R) for x, y in zip(r, s)),
                        'C(X) S = det X S C(X) failed')
            if samples:
                print(f'    C(X) S = det X . S C(X) held for {samples} random orthogonal X')
                samples = 0
        print(f'  every non-very-even class: a det -1 stabilizer found')

    def p_count(k):
        return sum(1 for _ in partitions(k)) if k else 1
    for k in range(1, 7):
        cnt = sum(1 for l in partitions(4*k) if very_even(l))
        require(cnt == p_count(k), f'very even count at 4k = {4*k}')
    print('very even partitions of 4k are counted by p(k) for k = 1..6')


if __name__ == '__main__':
    main()
