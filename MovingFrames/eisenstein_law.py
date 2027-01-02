"""Phase 124: held-out test of the cubic unit law in Z[omega].
z^((p-eps)/3) = omega^j, j = m (p-eps)/3 - eps k mod 3.  Usage: eisenstein_law.py LO HI"""
import sys
LO, HI = int(sys.argv[1]), int(sys.argv[2])
sv = bytearray([1]) * (HI + 1); sv[0] = sv[1] = 0
for i in range(2, int(HI ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
def mul(x, y, M):
    a, b = x; c, d = y
    return ((a*c - b*d) % M, (a*d + b*c - b*d) % M)
def pw(x, n, M):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x, M)
        x = mul(x, x, M); n >>= 1
    return r
W = (0, 1)
G = [(1,7),(7,1),(4,9),(9,4),(2,9),(9,2),(1,9),(9,1),(3,10),(10,3),(3,11),(11,3)]
tot = bad = 0
for a, b in G:
    l = a*a - a*b + b*b
    # m with omega^-m g primary (= +-1 mod 3): omega^-1 = omega^2
    m = next(m for m in range(3) if (lambda h: h[1] % 3 == 0 and h[0] % 3 != 0)(mul(pw(W, 2*m, 3*10**6), (a, b), 3)))
    w = (-a * pow(b, -1, l)) % l
    wk = [pow(w, k, l) for k in range(3)]
    nb = n0 = 0
    for p in range(max(LO, 5), HI + 1):
        if not sv[p] or p == l: continue
        eps = 1 if p % 3 == 1 else -1; n = p - eps
        k = wk.index(pow((eps * p) % l, (l - 1) // 3, l))
        j = (m * (n // 3) - eps * k) % 3
        u = pw((a - b, -b), n // 3, p); v = pw((a, b), n // 3, p)
        nb += mul(pw(W, j, p), v, p) != u; n0 += 1
    print(f'g = {a}+{b}w, l = {l}, m = {m}: {n0} primes, exceptions {nb}')
    tot += n0; bad += nb
print(f'total {tot} cases, {bad} exceptions:', 'P200 holds' if bad == 0 else 'P200 KILLED')
