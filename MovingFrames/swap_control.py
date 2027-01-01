"""Phase 56 control, independent of the Lean proof. Ideals of Z[i] of norm
5^k are listed from a^2 + b^2 = 5^k. Weight s-data on powers of (2+i) and
t-data on powers of (2-i); compare with the exchanged weights. Untwisted sums
must agree for every s, t. When the profiles differ at depth m with both at
most 2, some ray character mod 11 (values in F_31) must separate the sums at
some k <= 2. Seed 565656. No external packages."""
import random
from math import comb
random.seed(565656)
M, h, q = 11, 30, 31
def mul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def red(x): return (x[0] % M, x[1] % M)
def norm_form(x):                       # associate with a > 0, b >= 0
    for _ in range(4):
        if x[0] > 0 and x[1] >= 0: return x
        x = mul(x, (0, 1))
def ideals(n): return [(a, b) for a in range(1, n + 1) if a * a <= n for b in range(n + 1) if a * a + b * b == n]
def powers(g, k):
    x = (1, 0)
    for _ in range(k): x = mul(x, g)
    return norm_form(x)
def table(g):
    d, x, k = {}, (1, 0), 0
    while x not in d: d[x] = k; x = red(mul(x, g)); k += 1
    return d
log = next(t for a in range(M) for b in range(M) if (a, b) != (0, 0) for t in [table((a, b))] if len(t) == 120)
root = next(r for r in range(1, q) if len({pow(r, k, q) for k in range(h)}) == h)
profile = lambda s, m: sum(min(m, x) for x in s)
coef = lambda d, k: comb(d - 1 + k, d - 1) if d else int(k == 0)     # 1/(1-X)^d
def weight(d, e, k):
    P, Q = powers((2, 1), k), powers((2, -1), k)
    return {I: coef(d, k) if I == P else coef(e, k) if I == Q else 0 for I in ideals(5 ** k)}
sep = 0
for _ in range(200):
    s, t = ([random.randint(1, 4) for _ in range(random.randint(0, 3))] for _ in 'st')
    for m in range(5):
        d, e = profile(s, m), profile(t, m)
        W = [(weight(d, e, k), weight(e, d, k)) for k in range(7)]
        assert all(sum(a.values()) == sum(b.values()) for a, b in W), (s, t, m)
        if d != e and max(d, e) <= 2:
            tw = lambda w, c: sum(v * pow(root, c * log[red(I)], q) for I, v in w.items()) % q
            assert any(tw(a, c) != tw(b, c) for a, b in W[:3] for c in range(h)), (s, t, m)
            sep += 1
assert sep > 0
print(f'200 random pairs, depths 0..4, k <= 6: untwisted sums always agree; '
      f'{sep} cases with different profiles <= 2 all separated by a character mod 11')
