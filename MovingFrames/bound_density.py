"""Phase 73 control: how often r(p) = B = (p -+ 1)/4, against the naive
random-element prediction sum phi(B)/B and the corrected prediction that
uses the square law (when 2 | B, r(p) | B/2 iff p = +-1 mod 5), which is
asserted for every prime in range. Pure Python."""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
sv = bytearray([1]) * (N + 1); sv[0] = sv[1] = 0
for i in range(2, int(N ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
def mul(x, y, m): a, b = x; c, d = y; return ((a*c - b*d) % m, (a*d + b*c) % m)
def pw(x, n, m):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x, m)
        x = mul(x, x, m); n >>= 1
    return r
def coll(j, m):
    u, w = pw((2, 1), j, m), pw((2, m - 1), j, m)
    return any(mul(e, u, m) == w for e in [(1, 0), (m-1, 0), (0, 1), (0, m-1)])
def pf(n):
    f, q = [], 2
    while q * q <= n:
        if n % q == 0:
            f.append(q)
            while n % q == 0: n //= q
        q += 1
    if n > 1: f.append(n)
    return f
def phi_ratio(n):
    r = 1.0
    for q in pf(n): r *= 1 - 1 / q
    return r
def full(p):
    B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
    assert coll(B, p)
    return B, all(not coll(B // q, p) for q in pf(B))
def depth_scan(p):                       # divisor scan, as in prime_control.py
    B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
    return min(d for d in range(1, B + 1) if B % d == 0 and coll(d, p)) == B
stat = {1: [0, 0.0, 0], 3: [0, 0.0, 0]}   # attained, expected, count
corr, cvar, sqlaw = 0.0, 0.0, 0
for p in range(3, N + 1):
    if not sv[p] or p == 5: continue
    B, f = full(p)
    if p < 20000: assert f == depth_scan(p), p
    s = stat[p % 4]; s[0] += f; s[1] += phi_ratio(B); s[2] += 1
    odd = phi_ratio(B) * (2 if B % 2 == 0 else 1)   # product over odd q only
    if B % 2 == 0:
        assert coll(B // 2, p) == (p % 5 in (1, 4)), p          # square law
        sqlaw += 1
        c = odd * (p % 5 in (2, 3))
    else: c = odd
    corr += c; cvar += c * (1 - c)
tot = [sum(stat[c][i] for c in (1, 3)) for i in range(3)]
for name, (a, e, n) in (('p = 1 mod 4', stat[1]), ('p = 3 mod 4', stat[3]), ('all', tot)):
    print(f'{name}: {n} primes, attained {a}, naive {e:.1f}, gap {100*(a-e)/e:+.2f}%')
a = tot[0]
print(f'square law held at all {sqlaw} primes with 2 | B; corrected prediction {corr:.1f}, '
      f'gap {100*(a-corr)/corr:+.2f}%, z = {(a-corr)/cvar**.5:+.1f}')
