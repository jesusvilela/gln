"""Phase 46 control over F_131, fresh seed 131131. N = Nb(diag(S, -S^T),
[[0, X], [-X^T, 0]]), X = E_{0,s-1}, as in Phase46.lean. For s = 1..5:
* N in so(split) with Jordan type [2s, 2s] (measured, not in Lean);
* L(N) = low.
For s = 3: the family parity of L(Y N Y^-1) against low equals det Y for 40
random orthogonal Y. Then a glue of the s = 3 and s = 1 witnesses has type
[6, 6, 2, 2] and L = low. No external packages."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import very_even_census as V
import mixed_control as MC

V.p = MC.p = p = 131
random.seed(131131)
V.random.seed(131131)

def blocks(A, B, C, D):
    return [ra + rb for ra, rb in zip(A, B)] + [rc + rd for rc, rd in zip(C, D)]
def Z(r): return [[0] * r for _ in range(r)]
def neg(M): return [[(-x) % p for x in r] for r in M]
def T(M): return [list(x) for x in zip(*M)]

def witness(s):
    S = [[int(r == c + 1) for c in range(s)] for r in range(s)]
    X = [[int(r == 0 and c == s - 1) for c in range(s)] for r in range(s)]
    A = blocks(S, Z(s), Z(s), neg(T(S)))
    B = blocks(Z(s), X, neg(T(X)), Z(s))
    n = 2 * s
    return n, blocks(A, B, Z(n), neg(T(A)))

def split(n):
    return [[int(c == (r + n) % (2 * n)) for c in range(2 * n)] for r in range(2 * n)]

def low(n):
    return MC.rref([[int(c == r) for c in range(2 * n)] for r in range(n)])

for s in range(1, 6):
    n, N = witness(s)
    V.require(V.is_lie(split(n), N), 'lie')
    V.require(V.jordan(N) == (2 * s, 2 * s), f'type {V.jordan(N)}')
    V.require(MC.L_of(N) == low(n), f'L = low at s={s}')
    print(f's={s}: type {V.jordan(N)}, L(N) = low')

n, N = witness(3)
G = split(n)
ok = 0
for _ in range(40):
    Y = V.random_orthogonal(G, random.randrange(1, 9))
    d = 1 if V.det(Y) == 1 else -1
    par = 1 if (len(MC.intersect(MC.L_of(V.mm(V.mm(Y, N), V.inverse(Y))), low(n))) - n) % 2 == 0 else -1
    ok += par == d
V.require(ok == 40, f'parity {ok}/40')
print('s=3: family parity = det Y on 40/40 random conjugates')

# glue in split coordinates: low_1, low_2, high_1, high_2
(a, N1), (b, N2) = witness(3), witness(1)
order = list(range(a)) + [2 * a + i for i in range(b)] + [a + i for i in range(a)] + [2 * a + b + i for i in range(b)]
D = [[0] * (2 * (a + b)) for _ in range(2 * (a + b))]
for i in range(2 * a):
    for j in range(2 * a):
        D[i][j] = N1[i][j]
for i in range(2 * b):
    for j in range(2 * b):
        D[2 * a + i][2 * a + j] = N2[i][j]
inv = {v: k for k, v in enumerate(order)}
Ng = [[D[order[r]][order[c]] for c in range(2 * (a + b))] for r in range(2 * (a + b))]
V.require(V.is_lie(split(a + b), Ng), 'glue lie')
V.require(V.jordan(Ng) == (6, 6, 2, 2), f'glue type {V.jordan(Ng)}')
V.require(MC.L_of(Ng) == low(a + b), 'glue L = low')
print('glue(s=3, s=1): type (6, 6, 2, 2), L = low')
