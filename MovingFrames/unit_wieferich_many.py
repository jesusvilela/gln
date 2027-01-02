"""Phase 144: pooled unit-Wieferich count for many rings Z[sqrt d]. Runs lw_units (built from
lw_units.c) per ring. Usage: unit_wieferich_many.py LWU_BINARY DLO DHI PMAX EXCLUDE_FILE"""
import sys, subprocess, re
from math import isqrt
binary, DLO, DHI, PMAX = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
excl = {int(l.split()[0]) for l in open(sys.argv[5])} if len(sys.argv) > 5 else set()
def sqfree(d): return all(d % (k*k) for k in range(2, isqrt(d) + 1))
def pell(d):
    a0 = isqrt(d); m, q, a = 0, 1, a0; h0, h1, k0, k1 = 1, a0, 0, 1
    while h1*h1 - d*k1*k1 not in (1, -1):
        m = a*q - m; q = (d - m*m) // q; a = (a0 + m) // q
        h0, h1 = h1, a*h1 + h0; k0, k1 = k1, a*k1 + k0
    return h1, k1, h1*h1 - d*k1*k1
K = 0; L = 0.0; R = 0
for d in range(DLO, DHI + 1):
    if not sqfree(d) or d in excl: continue
    x, y, s = pell(d); u = (x, y) if s == 1 else (x*x + d*y*y, 2*x*y)
    r = subprocess.run([binary, str(d), str(u[0]), str(u[1]), '0', str(PMAX)], capture_output=True, text=True)
    hits = r.stdout.split(); lam = float(re.search(r'lambda = sum 1/p = ([0-9.]+)', r.stderr).group(1))
    print(d, lam, ' '.join(hits), flush=True); K += len(hits); L += lam; R += 1
print(f'# {R} rings: {K} hits, lambda {L:.2f}, ratio {K/L:.4f} (SE {1/L**.5:.4f}, {(K/L-1)*L**.5:+.2f} SE)')
