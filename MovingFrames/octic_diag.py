"""Phase 89 exploratory diagnostic (post hoc): eighth and sixteenth powers, which look random."""
import sys, math
sys.argv=['x','4000000']
exec(open('/home/user/gln/MovingFrames/index_dist.py').read().split("obs = [0]")[0])
from collections import Counter
for e in (3,4):
    n=Counter(); t=Counter()
    for p in range(3, N+1):
        if not sv[p] or p==5: continue
        B=(p+1)//4 if p%4==3 else (p-1)//4
        if B % (2**(e-1)) : continue
        # is z a 2^(e-1) power? test coll(B/2^(e-1)); then is it 2^e power (if 2^e | B)?
        if B % (2**e): continue
        if not coll(B >> (e-1), p): continue
        key=(p % (2**(e+2)), p % 5, p % 25)
        n[key[:2]]+=1; t[key[:2]]+=coll(B >> e, p)
    print(f"given 2^{e} | B and z a 2^{e-1}-th power: P(z a 2^{e}-th power) by p mod {2**(e+2)}, p mod 5")
    for key in sorted(n): print(' ', key, n[key], round(t[key]/n[key],4))
