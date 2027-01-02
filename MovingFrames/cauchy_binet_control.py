"""Phase 31 control: Cauchy-Binet for n x n minors, brute force over the
integers. Independent of the Lean proof: minors by permutation expansion,
no exterior algebra. No external packages."""
import random
from itertools import combinations, permutations

random.seed(31)

def sign(p):
    s, seen = 1, [False]*len(p)
    for i in range(len(p)):
        if not seen[i]:
            j, L = i, 0
            while not seen[j]:
                seen[j], j, L = True, p[j], L + 1
            s *= (-1) ** (L - 1)
    return s

def det(M):
    n = len(M)
    total = 0
    for p in permutations(range(n)):
        t = sign(p)
        for i in range(n):
            t *= M[i][p[i]]
        total += t
    return total

def minor(X, s, t):
    return det([[X[i][j] for j in t] for i in s])

checked = 0
for m, n in ((3, 2), (4, 2), (5, 3), (6, 3)):
    for _ in range(5):
        A = [[random.randint(-9, 9) for _ in range(m)] for _ in range(m)]
        B = [[random.randint(-9, 9) for _ in range(m)] for _ in range(m)]
        AB = [[sum(A[i][k]*B[k][j] for k in range(m)) for j in range(m)] for i in range(m)]
        subs = list(combinations(range(m), n))
        for s in subs:
            for t in subs:
                lhs = minor(AB, s, t)
                rhs = sum(minor(A, s, u) * minor(B, u, t) for u in subs)
                if lhs != rhs:
                    raise ArithmeticError(f'Cauchy-Binet failed at m={m} n={n} s={s} t={t}')
                checked += 1
print(f'Cauchy-Binet held on {checked} minor identities (m, n) in (3,2),(4,2),(5,3),(6,3)')
