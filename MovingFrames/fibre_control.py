"""Exact control for Phases 22-24, with no external packages.

Ideals of Z[i] of norm 5^k are listed from all solutions of a^2+b^2 = 5^k,
grouped up to the four units. This does not use the monomial description
proved in Phase 20. Each ideal gets its ray label modulo M, the class of
a generator in (Z[i]/M)^x modulo the units, computed on every generator.
"""

def mul(x, y, m):
    a, b = x
    c, d = y
    return ((a*c - b*d) % m, (a*d + b*c) % m)

UNITS = [(1, 0), (-1, 0), (0, 1), (0, -1)]

def canon(x):
    """A fixed representative of x up to the units."""
    a, b = x
    return min([(a, b), (-a, -b), (-b, a), (b, -a)])

def label(x, m):
    """Ray label: the set of residues of the unit multiples of x."""
    return frozenset(mul(((u[0]) % m, u[1] % m), (x[0] % m, x[1] % m), m) for u in UNITS)

def ideals(k):
    n, r = 5**k, int((5**k)**0.5) + 1
    return {canon((a, b)) for a in range(-r, r+1) for b in range(-r, r+1) if a*a + b*b == n}

def power(x, k):
    z = (1, 0)
    for _ in range(k):
        a, b = z
        z = (a*x[0] - b*x[1], a*x[1] + b*x[0])
    return z

def require(c, msg):
    if not c:
        raise ArithmeticError(msg)

for k in range(0, 7):
    require(len(ideals(k)) == k + 1, f'norm 5^{k}: expected {k+1} ideals')

smallest = min(m for m in range(2, 100) if m % 5 and 4 * 25 < m*m)
require(smallest == 11, 'smallest admissible modulus for B = 2 is not 11')

for m, B in ((11, 2), (13, 2), (26, 3), (101, 4)):
    require(m % 5 and 4 * 5**B < m*m, 'hypothesis')
    for k in range(0, B + 1):
        target = label(power((2, 1), k), m)
        for x in ideals(k):
            for u in UNITS:   # every generator of the ideal gives one label
                y = (u[0]*x[0] - u[1]*x[1], u[0]*x[1] + u[1]*x[0])
                require(label(y, m) == label(x, m), 'generator dependence')
            if canon(x) != canon(power((2, 1), k)):
                require(label(x, m) != target, f'collision M={m}, k={k}, x={x}')
    print(f'M={m}, B={B}: every competitor of (2+i)^k, k <= {B}, has a different label')

# Negative control: at M = 11 the bound is not claimed past depth 2.
r = next(k for k in range(1, 50)
         if any(canon(x) != canon(power((2, 1), k)) and
                label(x, 11) == label(power((2, 1), k), 11) for x in ideals(k)))
print(f'M=11: first actual collision at depth {r}; the proof guarantees depth > 2')
