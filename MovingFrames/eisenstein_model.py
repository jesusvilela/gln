from math import gcd
N=10**7
sv=bytearray([1])*N; sv[0]=sv[1]=0
for i in range(2,int(N**.5)+1):
    if sv[i]: sv[i*i::i]=bytearray(len(sv[i*i::i]))
art=lambda q:1-1/(q*(q-1))
def P(skip):
    F=1.0
    for q in range(2,N):
        if sv[q] and q not in skip: F*=art(q)
    return F
leg=lambda a,q: pow(a%q,(q-1)//2,q)==1
# Z[i] check: G/mu4, fails at 2 iff 8|n and (l/p)=1; fails at l iff l|n and l-th power (prob 1/l)
def zi(l):
    M=8*l; s=c=0
    for p in range(M):
        if gcd(p,M)!=1: continue
        e=1 if p%4==1 else -1; n=(p-e)%M
        ok2=not(n%8==0 and leg(l,p) if False else 0)
        # (l/p) via reciprocity from p mod 8l: use Jacobi-free: pick actual prime in class
        c+=1
    return None
def jac(a,n):
    a%=n; r=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5): r=-r
        a,n=n,a
        if a%4==3 and n%4==3: r=-r
        a%=n
    return r if n==1 else 0
def model(l,ring):
    u,qs=(4,(2,)) if ring=='i' else (6,(2,3))
    M=(8 if ring=='i' else 36)*l; tot=0.0; c=0
    for p in range(1,M):
        if gcd(p,M)!=1: continue
        e=(1 if p%4==1 else -1) if ring=='i' else (1 if p%3==1 else -1)
        n=p-e; L=jac(l,p if p>0 else p+M)   # (l/p) depends only on p mod 4l
        if ring=='i':
            ok=not(n%8==0 and L==1)
        else:
            cube=pow((e*p)%l,(l-1)//3,l)==1
            ok=not(n%4==0 and L==1) and not(n%9==0 and cube)
        okl=1-(1/l if n%l==0 else 0)
        tot+=ok*okl; c+=1
    return P(set(qs)|{l})*tot/c
A=0.3739558136
for l in (5,13,17):
    print('Z[i] l',l,'recipe',round(model(l,'i'),6),'known C_l',round(A*(1+l*(l-1)/(2*(l*l-l-1))),6))
for l in (7,13,19,37):
    print('Z[w] l',l,'prediction',round(model(l,'w'),6))
se=(0.6*0.4/1270000)**.5
for l in (7,13,19,37):
    nv=P({2,3,l})*(3/4)*(8/9)*art(l)
    m=model(l,'w'); print(l,'entangled',round(m,6),'naive',round(nv,6),'gap/SE',round((m-nv)/se,1))
