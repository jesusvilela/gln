"""Phase 145: explicit witnesses x = a + b sqrt d (a, b odd), sigma = N(x)/4, k, with x^(3k) = 8^k u
for the norm-one unit u of Z[sqrt d], for every index-3 d in [2, 200]."""
import sys
sys.argv = [__file__.replace('cube_witness.py', 'unit_index.py'), '2', '200']
g = {'__file__': sys.argv[0]}; exec(open(sys.argv[0]).read().split("if __name__")[0], g)
from decimal import Decimal
ok = 0; D = [d for d in range(2, 201) if g['sqfree'](d) and g['index3'](d)]
def mul(x, y, d): return (x[0]*y[0] + d*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
for d in D:
    X, Y, s = g['pell'](d); u = (X, Y) if s == 1 else (X*X + d*Y*Y, 2*X*Y)
    found = None
    for b in range(1, 10**6, 2):
        for sg in (4, -4):
            a2 = d*b*b + sg
            a = int(Decimal(a2).sqrt()) if a2 > 0 else -1
            for aa in (a - 1, a, a + 1):
                if aa > 0 and aa*aa == a2 and aa % 2:
                    x = (aa, b); sigma = sg // 4
                    for k in (1, 2):
                        if sigma**k != 1: continue
                        p = (1, 0)
                        for _ in range(3*k): p = mul(p, x, d)
                        if p == (8**k * u[0], 8**k * u[1]): found = (aa, b, sigma, k)
        if found: break
    ok += found is not None
    print(d, found)
print(f'{ok} of {len(D)} index-3 d have a witness')
