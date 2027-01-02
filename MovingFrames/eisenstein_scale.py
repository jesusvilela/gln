"""Phase 167: slope of the Eisenstein bit on K = number of primes l in {3,5,7,11,13,17,19,31,37,43} at which
eps is a cube (nontrivial conditions only), by least squares with its standard error, and the mean of
d^(-1/6), for each of two sets of eisenstein_cube2 outputs. Usage: eisenstein_scale.py LOWFILES -- HIGHFILES"""
import sys
def stats(files):
    n = sx = sy = sxx = sxy = syy = 0.0; m6 = 0.0
    for f in files:
        for line in open(f):
            t = list(map(int, line.split())); d, e = t[0], t[1]; K = sum(x == 1 for x in t[4:])
            n += 1; sx += K; sy += e; sxx += K*K; sxy += K*e; syy += e*e; m6 += d ** (-1/6)
    vx = sxx/n - (sx/n)**2; b = (sxy/n - sx*sy/n/n)/vx
    res = syy/n - (sy/n)**2 - b*b*vx; se = (res/(n*vx))**.5
    return int(n), b, se, m6/n
i = sys.argv.index('--'); lo, hi = stats(sys.argv[1:i]), stats(sys.argv[i+1:])
for name, (n, b, se, m6) in (('low', lo), ('high', hi)):
    print(f'{name}: {n} d, slope per cube {b:+.5f} +- {se:.5f}, mean d^(-1/6) {m6:.5f}')
R = lo[1]/hi[1]; seR = abs(R)*((lo[2]/lo[1])**2 + (hi[2]/hi[1])**2)**.5; P = lo[3]/hi[3]
print(f'ratio low/high {R:.3f} +- {seR:.3f}; d^(-1/6) prediction {P:.3f} ({(R-P)/seR:+.2f} SE); constant effect 1 ({(R-1)/seR:+.2f} SE)')
from math import log
print(f'implied exponent {log(R)/log(P)/6 if R > 0 else float("nan"):.3f} x (1/6) units: theta = {log(R)/log(P)*(1/6):.4f}')
