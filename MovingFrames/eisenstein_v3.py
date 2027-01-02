"""Phase 154: aggregate `eisenstein_h3 --list` output (d, Eisenstein bit, h(-3d), omega) by v3(h).
Usage: eisenstein_v3.py FILE [FILE ...]"""
import sys
from collections import defaultdict
A = defaultdict(lambda: [0, 0, 0.0])
for f in sys.argv[1:]:
    for line in open(f):
        t = line.split()
        if len(t) != 4: continue
        d, e, h = int(t[0]), int(t[1]), int(t[2]); v = 0
        while h % 3 == 0: h //= 3; v += 1
        a = A[min(v, 3)]; a[0] += 1; a[1] += e; a[2] += d ** (-1/6)
for v in sorted(A):
    n, e, s = A[v]; c = (n/3 - e)/s; se = (n*0.3*0.7)**.5/s; sh = e/n; ss = (sh*(1-sh)/n)**.5
    print(f'v3(h) = {v}{"+" if v == 3 else ""}: {n} d, {e} Eisenstein, share {sh:.4f} +- {ss:.4f}, c = {c:.3f} +- {se:.3f}')
