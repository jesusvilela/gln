/* Phase 142: Wieferich primes for the unit of Z[sqrt D]. Prints primes p in [lo, hi), p >= 5,
   p not dividing D, with u^n = 1 mod p^2, n = p - (D/p), u = norm-one unit (ua + ub sqrt D).
   For D = 2, u = (1+sqrt2)^2 these are the Pell-Wieferich primes; for D = 5, u = phi^6, the
   Wall-Sun-Sun primes. Needs hi < 2^32. Build: gcc -O2 -o lwu MovingFrames/lw_units.c;
   run: ./lwu D ua ub lo hi.  LW_MODP=1: test mod p instead (every prime must print). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 M, DD;
static inline u64 mm(u64 a,u64 b){ return (u64)((u128)a*b%M); }
static void rmul(u64*a,u64*b,u64 c,u64 d){ u64 x=(mm(*a,c)+mm(DD,mm(*b,d)))%M, y=(mm(*a,d)+mm(*b,c))%M; *a=x;*b=y; }
static void rpow(u64 x,u64 y,u64 n,u64*ra,u64*rb){ u64 a=1,b=0; while(n){ if(n&1) rmul(&a,&b,x,y); rmul(&x,&y,x,y); n>>=1;} *ra=a;*rb=b; }
static int jac(long long x,long long n){ x%=n; if(x<0) x+=n; int r=1;
  while(x){ while(x%2==0){ x/=2; if(n%8==3||n%8==5) r=-r; } long long t=x; x=n; n=t; if(x%4==3&&n%4==3) r=-r; x%=n; }
  return n==1?r:0; }
static u64 smod(const char*s){ u64 r=0; for(;*s;s++) r=(mm(r,10)+(u64)(*s-'0'))%M; return r; }
int main(int argc,char**argv){
  int modp=getenv("LW_MODP")!=0;
  long long D=atoll(argv[1]); const char*sa=argv[2],*sb=argv[3];   /* phase 143: decimal strings, reduced mod p^2 */
  u64 lo=strtoull(argv[4],0,10), hi=strtoull(argv[5],0,10);
  u64 sq=1; while(sq*sq<hi) sq++;
  char*small=calloc(sq+1,1); for(u64 i=2;i<=sq;i++) if(!small[i]) for(u64 j=i*i;j<=sq;j+=i) small[j]=1;
  const u64 SEG=1<<24; char*seg=malloc(SEG); u64 count=0, tested=0; double lam=0;
  for(u64 base=lo; base<hi; base+=SEG){
    u64 top=base+SEG<hi?base+SEG:hi; memset(seg,0,top-base);
    for(u64 q=2;q<=sq;q++) if(!small[q]){ u64 s=(base+q-1)/q*q; if(s<q*q) s=q*q; for(u64 j=s;j<top;j+=q) seg[j-base]=1; }
    for(u64 p=base;p<top;p++){
      if(p<5||seg[p-base]||D%(long long)p==0) continue;
      M = modp ? p : p*p; DD=(u64)D%M; tested++; lam+=1.0/p;
      u64 n=p-jac(D,(long long)p), a,b; rpow(smod(sa),smod(sb),n,&a,&b);
      if(a==1&&b==0){ printf("%llu\n",(unsigned long long)p); count++; }
    }
  }
  fprintf(stderr,"D=%lld: %llu primes tested, %llu found, lambda = sum 1/p = %.4f\n",D,(unsigned long long)tested,(unsigned long long)count,lam);
  return 0;
}
