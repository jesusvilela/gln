"""Phase 171: Eisenstein share by genus split class (d1 mod 8, d2 mod 8) for d = pq with N(eps) = +1, and the
orientation differences (5,1) - (1,5) and (7,3) - (3,7), pooled by inverse variance. Usage: eisenstein_split.py FILES"""
import sys
from collections import Counter
n = Counter(); E = Counter()
for f in sys.argv[1:]:
    for line in open(f):
        d, e, a, b = map(int, line.split()); n[(a, b)] += 1; E[(a, b)] += e
for k in sorted(n): print(f'split class {k}: {n[k]} d, share {E[k]/n[k]:.4f}')
num = den = 0
for x, y in (((1, 5), (5, 1)), ((3, 7), (7, 3))):
    px, py = E[x]/n[x], E[y]/n[y]; se = (px*(1-px)/n[x] + py*(1-py)/n[y])**.5
    print(f'{y} minus {x}: {py-px:+.4f} ({(py-px)/se:+.2f} SE)'); num += (py-px)/se**2; den += 1/se**2
print(f'pooled orientation effect: {num/den:+.4f} ({num/den*den**.5:+.2f} SE)')
