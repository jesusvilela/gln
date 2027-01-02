"""Phase 173: at fixed omega, Eisenstein share for d with and without extra 2-power in the narrow class
number (2^omega | h+(d), i.e. 4-rank > 0, since the 2-rank is omega - 1), pooled by inverse variance over
omega = 2..5. Input: real_classno output (d, ebit, h+, omega). Usage: eisenstein_two.py FILES"""
import sys
from collections import Counter
n = Counter(); E = Counter()
for f in sys.argv[1:]:
    for line in open(f):
        d, e, h, w = map(int, line.split())
        if d % 3 == 0: continue
        assert h % (1 << (w - 1)) == 0, (d, h, w)          # genus theory check
        k = (min(w, 5), int(h % (1 << w) == 0)); n[k] += 1; E[k] += e
num = den = 0
for w in range(1, 6):
    for x in (0, 1):
        if n[(w, x)]: print(f'omega {w}, extra 2-power {x}: {n[(w,x)]} d, share {E[(w,x)]/n[(w,x)]:.4f}')
    if w >= 2 and n[(w, 0)] > 300 and n[(w, 1)] > 300:
        a, b = E[(w, 0)]/n[(w, 0)], E[(w, 1)]/n[(w, 1)]; se = (a*(1-a)/n[(w, 0)] + b*(1-b)/n[(w, 1)])**.5
        num += (b - a)/se**2; den += 1/se**2
print(f'pooled effect of extra 2-power at fixed omega: {num/den:+.4f} ({num/den*den**.5:+.2f} SE)' if den else 'too few d for a pooled estimate')
