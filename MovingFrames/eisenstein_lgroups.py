"""Phase 169: per-prime cube effect (share change when eps is a local cube, nontrivial cases) in a reference
and a test set of eisenstein_cube2 outputs; group means over SMALL = {3,5,7,11,13,17,19} and
LARGE = {31,37,43}, compared with the reference value scaled by the ratio of mean d^(-1/6).
Usage: eisenstein_lgroups.py REFFILES -- TESTFILES"""
import sys
from collections import Counter
LS = [3, 5, 7, 11, 13, 17, 19, 31, 37, 43]; SMALL, LARGE = LS[:7], LS[7:]
def run(files):
    n = Counter(); E = Counter(); m6 = N = 0
    for f in files:
        for line in open(f):
            t = list(map(int, line.split())); d, e = t[0], t[1]; N += 1; m6 += d ** (-1/6)
            for p, c in zip(LS, t[4:]):
                if c >= 0: n[(p, c)] += 1; E[(p, c)] += e
    out = {}
    for p in LS:
        a, b = E[(p, 0)]/n[(p, 0)], E[(p, 1)]/n[(p, 1)]
        out[p] = (b - a, (a*(1-a)/n[(p, 0)] + b*(1-b)/n[(p, 1)])**.5)
    return out, m6/N, N
i = sys.argv.index('--'); ref, mr, nr = run(sys.argv[1:i]); tst, mt, nt = run(sys.argv[i+1:]); f = mt/mr
print(f'reference {nr} d, test {nt} d, d^(-1/6) scale factor {f:.4f}')
for p in LS: print(f'l {p}: reference {ref[p][0]:+.4f} +- {ref[p][1]:.4f}; test {tst[p][0]:+.4f} +- {tst[p][1]:.4f}; scaled prediction {f*ref[p][0]:+.4f}')
for name, G in (('small', SMALL), ('large', LARGE)):
    t = sum(tst[p][0] for p in G)/len(G); pr = f*sum(ref[p][0] for p in G)/len(G)
    se = (sum(tst[p][1]**2 + (f*ref[p][1])**2 for p in G))**.5/len(G)
    print(f'{name} group: test {t:+.5f}, scaled prediction {pr:+.5f}, difference {(t-pr)/se:+.2f} SE')
