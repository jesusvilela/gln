"""Phase 53 control, independent of the Lean proof. For inert M in {3, 7, 11}
the group (Z[i]/M)^* is cyclic; its quotient by the global units has order
h = (M^2 - 1)/4. Characters take values in F_q with q = 1 mod h, so every
check is exact. Compares chi extended by zero with the Phase 23 convention
(value 1 off the units): multiplicativity on all pairs of ideals of norm
<= 130, and multiplicativity in n of a_n = sum over ideals of norm n. No
external packages."""
from math import gcd
LIM = 130
def mul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def norm(x): return x[0] ** 2 + x[1] ** 2
# one generator per nonzero ideal: a > 0, b >= 0
def ideals(n): return [(a, b) for a in range(1, n + 1) if a * a <= n for b in range(0, n + 1) if a * a + b * b == n]

for M, h, q in ((3, 2, 3), (7, 12, 13), (11, 30, 31)):
    red = lambda x: (x[0] % M, x[1] % M)
    def order_log(g):
        d, x, k = {}, (1, 0), 0
        while x not in d: d[x] = k; x = red(mul(x, g)); k += 1
        return d
    log = next(l for a in range(M) for b in range(M) if (a, b) != (0, 0)
               for l in [order_log((a, b))] if len(l) == M * M - 1)
    assert all(log[red(u)] % h == 0 for u in ((1, 0), (-1, 0), (0, 1), (0, -1)))
    root = next(r for r in range(1, q) if len({pow(r, k, q) for k in range(h)}) == h)
    small = [x for n in range(1, LIM + 1) for x in ideals(n)]
    old_mult = old_an = 0
    for c in range(h):
        z = pow(root, c, q)
        val = lambda x, off: pow(z, log[red(x)] % h, q) if red(x) in log else off
        for off in (0, 1):
            bad = sum(val(mul(x, y), off) != val(x, off) * val(y, off) % q for x in small for y in small)
            N = 11 * 11 * 5 if M == 11 else M * M * 5
            a = {n: sum(val(x, off) for x in ideals(n)) % q for n in range(1, N + 1)}
            badn = sum(a[m * n] != a[m] * a[n] % q for m in range(1, N + 1)
                       for n in range(1, N // m + 1) if gcd(m, n) == 1)
            if off == 0: assert bad == badn == 0, (M, c)
            else: old_mult += bad > 0; old_an += badn > 0
    assert old_mult > 0 and old_an > 0
    print(f'M={M}: {h} characters, {len(small)} ideals; extended by zero: no failure; '
          f'old convention: {old_mult} characters not multiplicative, {old_an} with a_n not multiplicative')
