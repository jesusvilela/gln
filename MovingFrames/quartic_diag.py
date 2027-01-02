"""Phase 89 exploratory diagnostic (post hoc): the fourth-power bit by p mod 16 and p mod 5, and the 5-part."""
# exploratory (post hoc): 2-part and 5-part of the index, split by residue classes
import sys, math
sys.argv=['x','2000000']
exec(open('/home/user/gln/MovingFrames/index_dist.py').read().split("obs = [0]")[0])
from collections import Counter
t2=Counter(); t5=Counter(); n2=Counter(); n5=Counter()
for p in range(3, N+1):
    if not sv[p] or p==5: continue
    B=(p+1)//4 if p%4==3 else (p-1)//4
    f=pf(B); r=B
    for q in f:
        while r%q==0 and coll(r//q,p): r//=q
    k=B//r
    if B%4==0 and p%5 in (1,4):   # z a square; is it a 4th power?  model: P(4 | k) = 1/2
        key=('4|B,sq', p%16, p%5)
        n2[key]+=1; t2[key]+= (k%4==0)
    if B%5==0:
        key=('5|B', p%4, p%5 in (1,4), p%25)
        n5[key[:3]]+=1; t5[key[:3]]+= (k%5==0)
print("P(4 | k) given 4 | B and z square (model 1/2), by p mod 16, p mod 5:")
for key in sorted(n2): print(key, n2[key], round(t2[key]/n2[key],4))
print("P(5 | k) given 5 | B (model 1/5), by p mod 4, square:")
for key in sorted(n5): print(key, n5[key], round(t5[key]/n5[key],4))
