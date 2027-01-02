"""Phase 65 control. r(p) computed by direct iteration as in ray_control.py
(least s > 0 with (2-i)^s = e (2+i)^s mod p, e a unit), not by the Phase 64
criterion. Checks r(p) | (p+1)/4 for p = 3 mod 4 (proved in Phase 65) and
r(p) | (p-1)/4 for p = 1 mod 4 (proved in Phase 67). No external packages."""
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n**.5) + 1))
def mul(x, y, m): a, b = x; c, d = y; return ((a*c - b*d) % m, (a*d + b*c) % m)
def depth(m):
    units = [(1, 0), (m-1, 0), (0, 1), (0, m-1)]; u = w = (1, 0)
    for s in range(1, m + 2):
        u, w = mul(u, (2, 1), m), mul(w, (2, m-1), m)
        if any(mul(e, u, m) == w for e in units): return s
    raise ArithmeticError(m)
n3 = n1 = full = 0
for p in range(3, 20000):
    if p == 5 or not isprime(p): continue
    r = depth(p); n = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
    assert n % r == 0, (p, r, n)
    if p % 4 == 3: n3 += 1
    else: n1 += 1
    full += r == n
print(f'r(p) | (p+1)/4 for all {n3} primes p = 3 mod 4 below 20000 (proved case)')
print(f'r(p) | (p-1)/4 for all {n1} primes p = 1 mod 4 below 20000, p != 5 (proved case, Phase 67)')
print(f'r(p) equals the bound for {full} of {n1 + n3} primes')
