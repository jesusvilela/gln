"""Phase 162: Eisenstein share by (min(v3(h(-3d)), 2), 3 | h(d)), for primes and for all d, and the gap
v3 >= 2 minus v3 = 1 within the rank-jump cells (3 does not divide h(d)).
Usage: eisenstein_jump_v3.py REAL H3 [REAL H3 ...]"""
import sys
from collections import Counter
def v3(h):
    v = 0
    while h % 3 == 0: h //= 3; v += 1
    return v
n = Counter(); E = Counter()
for rf, hf in zip(sys.argv[1::2], sys.argv[2::2]):
    R = {}
    for line in open(rf):
        d, e, h, w = map(int, line.split()); R[d] = h
    for line in open(hf):
        d, e, hi, w = map(int, line.split())
        if d not in R: continue
        for g in ('all', 'primes') if w == 1 else ('all',):
            k = (g, min(v3(hi), 2), int(R[d] % 3 == 0)); n[k] += 1; E[k] += e
for k in sorted(n): print(f'{k[0]}: v3 {k[1]}{"+" if k[1] == 2 else ""}, 3|h(d) {k[2]}: {n[k]} d, share {E[k]/n[k]:.4f}')
for g in ('primes', 'all'):
    a, b = (g, 1, 0), (g, 2, 0); pa, pb = E[a]/n[a], E[b]/n[b]
    se = (pa*(1-pa)/n[a] + pb*(1-pb)/n[b])**.5
    print(f'{g}, rank-jump cells: v3>=2 minus v3=1 = {pb-pa:+.4f} ({(pb-pa)/se:+.2f} SE)')
