"""Phase 166: analysis of eisenstein_cube2 --list output. (1) per prime, share when eps is / is not a local
cube (nontrivial cases only); (2) dose: k = number of l in {7, 13, 19, 31} at which eps is a cube
(nontrivial condition), over all d, pooled k >= 3; (3) at fixed omega, the effect of d having a prime
factor = 1 mod 3, pooled by inverse variance.
Usage: eisenstein_cube2.py FILE [FILE ...]"""
import sys
from collections import Counter
LS = [3, 5, 7, 11, 13, 17, 19, 31, 37, 43]
n = Counter(); E = Counter()
for f in sys.argv[1:]:
    for line in open(f):
        t = list(map(int, line.split())); d, e, w, p1 = t[:4]; fl = dict(zip(LS, t[4:]))
        for l in LS:
            if fl[l] >= 0: n[('l', l, fl[l])] += 1; E[('l', l, fl[l])] += e
        k = min(sum(fl[l] == 1 for l in (7, 13, 19, 31)), 3); n[('k', k)] += 1; E[('k', k)] += e
        n[('w', min(w, 5), p1)] += 1; E[('w', min(w, 5), p1)] += e
def z(a, b):
    pa, pb = E[a]/n[a], E[b]/n[b]; se = (pa*(1-pa)/n[a] + pb*(1-pb)/n[b])**.5; return pb - pa, se
for l in LS:
    dlt, se = z(('l', l, 0), ('l', l, 1))
    print(f'l {l}: not cube {n[("l",l,0)]} share {E[("l",l,0)]/n[("l",l,0)]:.4f}; cube {n[("l",l,1)]} share {E[("l",l,1)]/n[("l",l,1)]:.4f}; diff {dlt:+.4f} ({dlt/se:+.2f} SE)')
for k in range(4): print(f'k {k}{"+" if k == 3 else ""}: {n[("k",k)]} d, share {E[("k",k)]/n[("k",k)]:.4f}')
dlt, se = z(('k', 0), ('k', 2)); d3, s3 = z(('k', 0), ('k', 3)); print(f'k>=2 vs k=0: k=2 {dlt/se:+.2f} SE, k=3+ {d3/s3:+.2f} SE')
num = den = 0
for w in range(1, 6):
    if n[('w', w, 0)] < 300 or n[('w', w, 1)] < 300: continue
    dlt, se = z(('w', w, 0), ('w', w, 1)); num += dlt/se**2; den += 1/se**2
    print(f'omega {w}: no prime = 1 mod 3: {n[("w",w,0)]} share {E[("w",w,0)]/n[("w",w,0)]:.4f}; has one: {n[("w",w,1)]} share {E[("w",w,1)]/n[("w",w,1)]:.4f}; diff {dlt/se:+.2f} SE')
print(f'pooled effect of a prime factor = 1 mod 3 at fixed omega: {num/den:+.4f} ({num/den*den**.5:+.2f} SE)')
