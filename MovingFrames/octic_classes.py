"""Phase 96: the eighth-power bit of z = (2+i)/(2-i) by residue class of p
mod 800 (and the fourth-power bit mod 80 as a control). Pure Python.
Usage: octic_classes.py N"""
import sys, math
from collections import Counter
N = int(sys.argv[1]) if len(sys.argv) > 1 else 50000000
sv = bytearray([1]) * (N + 1); sv[0] = sv[1] = 0
for i in range(2, int(N ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
def mul(x, y, m): u, v = x; c, d = y; return ((u*c - v*d) % m, (u*d + v*c) % m)
def pw(x, n, m):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x, m)
        x = mul(x, x, m); n >>= 1
    return r
def coll(j, p):
    u, w = pw((2, 1), j, p), pw((2, p - 1), j, p)
    return any(mul(e, u, p) == w for e in [(1, 0), (p-1, 0), (0, 1), (0, p-1)])
n4, t4, n8, t8 = Counter(), Counter(), Counter(), Counter()
for p in range(7, N + 1):
    if not sv[p]: continue
    B = (p + 1) // 4 if p % 4 == 3 else (p - 1) // 4
    if B % 4 or p % 5 not in (1, 4): continue
    four = coll(B // 4, p)
    n4[p % 80] += 1; t4[p % 80] += four
    if four and B % 8 == 0:
        n8[p % 800] += 1; t8[p % 800] += coll(B // 8, p)
det = sorted(c for c in n4 if t4[c] in (0, n4[c]))
print(f'control: fourth-power bit mod 80 is deterministic in classes {det} (of {sorted(n4)})')
chi, df, worst = 0.0, 0, 0.0
for c in sorted(n8):
    if n8[c] < 200: continue
    z = (t8[c] - n8[c] / 2) / math.sqrt(n8[c] / 4)
    chi += z * z; df += 1; worst = max(worst, abs(z))
# chi-square p-value via Wilson-Hilferty
x = ((chi / df) ** (1/3) - (1 - 2/(9*df))) / math.sqrt(2/(9*df))
pval = 0.5 * math.erfc(x / math.sqrt(2))
print(f'eighth-power bit: {sum(n8.values())} primes, {df} classes mod 800; max |z| = {worst:.2f}; chi2 = {chi:.1f} on {df} df, p ~ {pval:.3f}')
print('no octic congruence seen' if worst < 4 and pval > 0.001 else 'KILL: candidate octic congruence')
