"""Phase 83 control (written after the lists were known, so not blind)."""
# Lucas-Wieferich test U_{p-eps}(P,Q) = 0 mod p^2, P = 2a, Q = l, D = -4b^2, against the phase 80/82 lists
import math
def U(n,P,Q,m):
    # U_n mod m via 2x2 matrix power [[P,-Q],[1,0]]
    def mm(A,B): return [[(A[0][0]*B[0][0]+A[0][1]*B[1][0])%m,(A[0][0]*B[0][1]+A[0][1]*B[1][1])%m],[(A[1][0]*B[0][0]+A[1][1]*B[1][0])%m,(A[1][0]*B[0][1]+A[1][1]*B[1][1])%m]]
    R=[[1,0],[0,1]]; M=[[P%m,(-Q)%m],[1,0]]
    while n:
        if n&1: R=mm(R,M)
        M=mm(M,M); n>>=1
    return R[1][0]
def isprime(n): return n>1 and all(n%d for d in range(2,math.isqrt(n)+1))
lists={5:[463],13:[73],17:[313],29:[],37:[41,223919,4242247],41:[3,7,11,31247],53:[3,157],61:[7,101089],73:[13,19,33119],89:[],97:[3,127,947,4049,18553],101:[3,89,1597]}
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 300000
for l,L in lists.items():
    a=next(x for x in range(1,l) if math.isqrt(l-x*x)**2==l-x*x); b=math.isqrt(l-a*a)
    if l==5: a,b=2,1
    lw=[p for p in range(3,N) if isprime(p) and p!=l and b%p and U(p-(1 if p%4==1 else -1),2*a,l,p*p)==0]
    mine=[p for p in L if p<N]
    deg=[p for p in mine if b%p==0]
    print(l,(a,b),'LW:',lw,'mine:',mine,'p|b:',deg, 'agree' if sorted(lw)==sorted(x for x in mine if b%x) else 'DIFFER')
