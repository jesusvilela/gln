"""Phase 33 control, written before the Lean result was inspected against it.

* Laplace (C_n X)^T H C_k X = det X . H over Z, for random X, with H built
  from inversion counts of s ++ t. Minors come from permutation expansion,
  independent of the exterior algebra.
* Negative control: with the signs of H removed, the identity must fail.
* The block forms B of very_even_census.py satisfy B B = 1, the hypothesis
  of the Lean theorems star_commute and rank_invariant.
No external packages.
"""
import random
from itertools import combinations, permutations
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import very_even_census as V

random.seed(33)

def sign(p):
    return (-1) ** sum(1 for i in range(len(p)) for j in range(i+1, len(p)) if p[i] > p[j])

def det(M):
    n = len(M)
    total = 0
    for p in permutations(range(n)):
        t = sign(p)
        for i in range(n):
            t *= M[i][p[i]]
        total += t
    return total

def compound(X, n):
    subs = list(combinations(range(len(X)), n))
    return subs, [[det([[X[i][j] for j in t] for i in s]) for t in subs] for s in subs]

def require(c, msg):
    if not c:
        raise ArithmeticError(msg)

def laplace_holds(X, n, k, signed=True):
    sn, Cn = compound(X, n)
    sk, Ck = compound(X, k)
    H = [[(sign(list(s) + list(t)) if signed else 1) if not set(s) & set(t) else 0
          for t in sk] for s in sn]
    d = det(X)
    for a in range(len(sn)):
        for b in range(len(sk)):
            lhs = sum(Cn[u][a] * H[u][w] * Ck[w][b] for u in range(len(sn)) for w in range(len(sk)))
            if lhs != d * H[a][b]:
                return False
    return True

count = 0
for n, k in ((1, 2), (2, 2), (2, 3), (3, 3)):
    for _ in range(3):
        X = [[random.randint(-5, 5) for _ in range(n+k)] for _ in range(n+k)]
        require(laplace_holds(X, n, k), f'Laplace failed at n={n} k={k}')
        count += 1
print(f'Laplace held for {count} random integer matrices, (n,k) in (1,2),(2,2),(2,3),(3,3)')

failed = 0
for _ in range(5):
    X = [[random.randint(-5, 5) for _ in range(4)] for _ in range(4)]
    failed += not laplace_holds(X, 2, 2, signed=False)
require(failed >= 4, 'negative control: unsigned H should fail')
print(f'negative control: unsigned H fails on {failed}/5 random 4x4 matrices')

V.p = 101
forms = 0
for m in (4, 6, 8):
    for lam in (l for l in V.partitions(m) if V.orthogonal(l)):
        B = V.build(lam)[0]
        require(V.mm(B, B) == V.eye(m), f'B B = 1 fails for {lam}')
        forms += 1
print(f'all {forms} census block forms (2n = 4, 6, 8) satisfy B B = 1')

# Phase 34 control: the split form pairing i <-> i + n on Fin(2n).
for n in (1, 2, 3, 4):
    m = 2 * n
    G = [[int(j == (i + n) % m) for j in range(m)] for i in range(m)]
    require(det(G) == (-1) ** (n * n), f'det split at n={n}')
    subs, CG = compound(G, n)
    Hm = [[sign(list(s) + list(t)) if not set(s) & set(t) else 0 for t in subs] for s in subs]
    S = [[sum(CG[i][k] * Hm[k][j] for k in range(len(subs))) for j in range(len(subs))]
         for i in range(len(subs))]
    SS = [[sum(S[i][k] * S[k][j] for k in range(len(subs))) for j in range(len(subs))]
          for i in range(len(subs))]
    require(SS == [[int(i == j) for j in range(len(subs))] for i in range(len(subs))],
            f'S^2 = 1 at n={n}')
print('split form: det = (-1)^(n n) and S^2 = 1 for 2n = 2, 4, 6, 8')
