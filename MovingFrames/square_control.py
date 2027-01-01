"""Phase 36 control over F_107, fresh seed. N = [[A, B], [0, -A^T]] with
A = [[0, I], [0, 0]] and B = [[0, 0], [0, J]] in blocks, as in Phase36.lean.
* 2n = 8, 16: N in so(G), Jordan type [4]^(2k), N^2 = [[0, a], [0, 0]].
* 2n = 8: the star sign of C_4(X N^2 X^-1) is +1 on 100 SO-conjugates and
  -1 on 100 conjugates of determinant -1. No external packages."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import very_even_census as V

V.p = p = 107
random.seed(107107)
V.random.seed(107107)

def blocks(A, B, C, D):
    return [ra + rb for ra, rb in zip(A, B)] + [rc + rd for rc, rd in zip(C, D)]
def Z(k): return [[0] * k for _ in range(k)]
def J(k):
    h = k // 2
    return blocks(Z(h), V.eye(h), [[(p - 1) * (i == j) for j in range(h)] for i in range(h)], Z(h))

def construct(k):
    m, n = 2 * k, 4 * k
    A = blocks(Z(m), V.eye(m), Z(m), Z(m))
    B = blocks(Z(m), Z(m), Z(m), J(m))
    negAt = [[(-x) % p for x in r] for r in zip(*A)]
    N = blocks(A, B, Z(n), negAt)
    G = [[int(j == (i + n) % (2 * n)) for j in range(2 * n)] for i in range(2 * n)]
    return n, G, N

for k in (1, 2):
    n, G, N = construct(k)
    N2 = V.mm(N, N)
    V.require(V.is_lie(G, N), 'lie')
    V.require(V.jordan(N) == (4,) * (2 * k), f'Jordan type at 2n={2*n}')
    V.require(all(N2[i][j] == 0 for i in range(2 * n) for j in range(2 * n)
                  if not (i < n <= j)), 'N^2 shape')
    print(f'2n={2*n}: N in so(G), Jordan type {V.jordan(N)}, N^2 = [[0, a], [0, 0]]')

n, G, N = construct(1)
comp, S = V.hodge(G, n)
def sign_of(M):
    C = comp(M); SC = V.mm(S, C)
    if SC == C: return 1
    if all((x + y) % p == 0 for r, s in zip(SC, C) for x, y in zip(r, s)): return -1
    return 0
got = {1: [], -1: []}
while min(len(got[1]), len(got[-1])) < 100:
    X = V.random_orthogonal(G, random.randrange(1, 9))
    d = 1 if V.det(X) == 1 else -1
    if len(got[d]) < 100:
        M = V.mm(V.mm(X, N), V.inverse(X))
        got[d].append(sign_of(V.mm(M, M)))
V.require(set(got[1]) == {1} and set(got[-1]) == {-1}, f'signs {set(got[1])} {set(got[-1])}')
print('2n=8: the N^2 sign is +1 on 100 SO-conjugates and -1 on 100 det -1 conjugates')
