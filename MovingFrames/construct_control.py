"""Phase 58 control. For every partition of n <= 9 with the allowed
multiplicities, build the form and nilpotent of the Lean construction and
check them. The construction is the one in the proof, so this is a check of
the formulas, not independent evidence. The Jordan type is read from ranks
of powers over F_101. No external packages."""
q = 101
def partitions(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for r in partitions(n - k, k): yield (k,) + r
def rank(A):
    M = [list(r) for r in A]; n = len(M); rk = 0
    for c in range(n):
        pv = next((i for i in range(rk, n) if M[i][c] % q), None)
        if pv is None: continue
        M[rk], M[pv] = M[pv], M[rk]; iv = pow(M[rk][c], -1, q)
        for i in range(rk + 1, n):
            f = M[i][c] * iv % q
            if f: M[i] = [(a - f * b) % q for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
def mm(A, B): R = range(len(A)); return [[sum(A[i][k] * B[k][j] for k in R) for j in R] for i in R]
for eps, name in ((1, 'orthogonal'), (-1, 'symplectic')):
    done = skipped = 0
    for n in range(1, 10):
        for p in partitions(n):
            bad = [d for d in set(p) if eps * (-1) ** (d + 1) == -1]
            if any(p.count(d) % 2 for d in bad): skipped += 1; continue
            tau, s = list(range(len(p))), [1] * len(p)
            for d in bad:
                I = [i for i in range(len(p)) if p[i] == d]
                for i, j in zip(I[::2], I[1::2]): tau[i], tau[j], s[j] = j, i, -1
            T = [(i, a) for i in range(len(p)) for a in range(p[i])]
            G = [[s[i] * (-1) ** a if j == tau[i] and a + b + 1 == p[i] else 0 for j, b in T] for i, a in T]
            N = [[int(i == j and a == b + 1) for j, b in T] for i, a in T]
            R = range(n)
            assert all(G[y][x] == eps * G[x][y] for x in R for y in R)
            assert mm(G, G) == [[eps * (x == y) for y in R] for x in R]
            A, B = mm([list(c) for c in zip(*N)], G), mm(G, N)
            assert all(A[x][y] + B[x][y] == 0 for x in R for y in R)
            r, P = [n], N
            for _ in range(n + 1): r.append(rank(P)); P = mm(P, N)
            t = tuple(d for d in range(n, 0, -1) for _ in range(r[d - 1] - 2 * r[d] + r[d + 1]))
            assert t == p; done += 1
    print(f'{name}: {done} allowed partitions of n <= 9 all realized, {skipped} excluded by parity')
