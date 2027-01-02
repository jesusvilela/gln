"""Phase 59 control. Random invertible G, G' over F_101, both symmetric
(n = 2, 3) or both alternating (n = 4). When A = G^-1 G' is diagonalizable
over F_101 with square eigenvalues, interpolate a polynomial square root a
and check a^T G a = G'. Same algebra as the proof, so it checks the formula
only. The negative over F_3 is a separate brute-force search for n = 2. Seed
595959. No external packages."""
import itertools, random
random.seed(595959)
q = 101
root = {x * x % q: x for x in range(1, q)}
def mm(A, B, q=q): R = range(len(A)); return [[sum(A[i][k] * B[k][j] for k in R) % q for j in R] for i in R]
def T(A): return [list(c) for c in zip(*A)]
def I(n, c=1): return [[c * (i == j) for j in range(n)] for i in range(n)]
def add(A, B, c=1): return [[(x + c * y) % q for x, y in zip(r, s)] for r, s in zip(A, B)]
def inv(A):
    n = len(A); M = [list(r) + e for r, e in zip(A, I(n))]
    for c in range(n):
        pv = next((i for i in range(c, n) if M[i][c]), None)
        if pv is None: return None
        M[c], M[pv] = M[pv], M[c]; v = pow(M[c][c], -1, q); M[c] = [x * v % q for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]: f = M[i][c]; M[i] = [(a - f * b) % q for a, b in zip(M[i], M[c])]
    return [r[n:] for r in M]
def form(n, eps):
    G = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + (eps < 0), n): G[i][j] = x = random.randrange(q); G[j][i] = eps * x % q
    return G
for n, eps in ((2, 1), (3, 1), (4, -1)):
    hits = 0
    for _ in range(2000):
        G, H = form(n, eps), form(n, eps); Gi = inv(G)
        if Gi is None or inv(H) is None: continue
        A = mm(Gi, H)
        ev = [x for x in range(q) if inv(add(A, I(n), -x)) is None]
        P = I(n)
        for x in ev: P = mm(P, add(A, I(n), -x))
        if any(map(any, P)) or any(x not in root for x in ev): continue
        a = [[0] * n for _ in range(n)]
        for x in ev:
            L = I(n, root[x])
            for y in ev:
                if y != x: L = mm(L, add(A, I(n), -y)); v = pow(x - y, -1, q); L = [[z * v % q for z in r] for r in L]
            a = add(a, L)
        assert mm(a, a) == A and mm(mm(T(a), G), a) == H
        hits += 1
    assert hits > 20
    print(f"n={n}, {'symmetric' if eps > 0 else 'alternating'}: {hits} of 2000 pairs had a root in F_101, all give G'")
D = [[1, 0], [0, 2]]
assert not any(mm(T(X), X, 3) == D for e in itertools.product(range(3), repeat=4) for X in [[e[:2], e[2:]]])
print('F_3: diag(1,1) and diag(1,-1) are not congruent, so algebraic closure is needed')
