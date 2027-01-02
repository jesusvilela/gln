"""Phase 161: among primes (omega = 1), Eisenstein share by (3 | h(-3p), 3 | h(p)), and the gap between the
rank-jump cell (imaginary only) and the both cell. Usage: eisenstein_jump_primes.py REAL H3 [REAL H3 ...]"""
import sys
from collections import Counter
n = Counter(); E = Counter()
for rf, hf in zip(sys.argv[1::2], sys.argv[2::2]):
    R = {}
    for line in open(rf):
        d, e, h, w = map(int, line.split()); R[d] = h
    for line in open(hf):
        d, e, hi, w = map(int, line.split())
        if w != 1 or d not in R: continue
        k = (hi % 3 == 0, R[d] % 3 == 0); n[k] += 1; E[k] += e
for k in sorted(n): print(f'3|h(-3p) {int(k[0])}, 3|h(p) {int(k[1])}: {n[k]} primes, share {E[k]/n[k]:.4f}')
p = {k: E[k]/n[k] for k in n}; a, b = (True, False), (True, True)
se = (p[a]*(1-p[a])/n[a] + p[b]*(1-p[b])/n[b])**.5
print(f'both minus imaginary-only: {p[b]-p[a]:+.4f} ({(p[b]-p[a])/se:+.2f} SE)')
