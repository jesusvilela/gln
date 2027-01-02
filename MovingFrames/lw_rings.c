/* Phase 127: Lucas-Wieferich search in Z[omega] (ring w, omega^2 = -1 - omega) and
   Z[sqrt-2] (ring s). Prints primes p in [lo, hi), p != l, p > 3, with
   conj(g)^n = g^n mod p^2, n = p - eps (eps = p mod 3 for w, (-2/p) for s):
   i.e. z = conj(g)/g has z^(p-eps) = 1 mod p^2. Needs hi < 2^32.
   Build: gcc -O2 -o lw MovingFrames/lw_rings.c; run: ./lw w|s lo hi a b */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 M; static int R;
static inline u64 mm(u64 a,u64 b){ return (u64)((u128)a*b%M); }
static void rmul(u64*a,u64*b,u64 c,u64 d){ u64 x,y, bd=mm(*b,d);
  if(R=='w'){ x=(mm(*a,c)+M-bd)%M; y=((mm(*a,d)+mm(*b,c))%M+M-bd)%M; }
  else { x=(mm(*a,c)+M-(2*bd)%M)%M; y=(mm(*a,d)+mm(*b,c))%M; }
  *a=x;*b=y; }
static void rpow(u64 x,u64 y,u64 n,u64*ra,u64*rb){ u64 a=1,b=0; while(n){ if(n&1) rmul(&a,&b,x,y); rmul(&x,&y,x,y); n>>=1;} *ra=a;*rb=b; }
int main(int argc,char**argv){
  int modp=getenv("LW_MODP")!=0; /* positive control: test mod p, every prime must print */
  R=argv[1][0]; u64 lo=strtoull(argv[2],0,10), hi=strtoull(argv[3],0,10);
  long long ga=atoll(argv[4]), gb=atoll(argv[5]);
  u64 L = R=='w' ? ga*ga-ga*gb+gb*gb : ga*ga+2*gb*gb;
  long long ca = R=='w' ? ga-gb : ga, cb = -gb;      /* conjugate */
  u64 sq=1; while(sq*sq<hi) sq++;
  char*small=calloc(sq+1,1); for(u64 i=2;i<=sq;i++) if(!small[i]) for(u64 j=i*i;j<=sq;j+=i) small[j]=1;
  const u64 SEG=1<<24; char*seg=malloc(SEG); u64 count=0;
  for(u64 base=lo; base<hi; base+=SEG){
    u64 top=base+SEG<hi?base+SEG:hi; memset(seg,0,top-base);
    for(u64 q=2;q<=sq;q++) if(!small[q]){ u64 s=(base+q-1)/q*q; if(s<q*q) s=q*q; for(u64 j=s;j<top;j+=q) seg[j-base]=1; }
    for(u64 p=base;p<top;p++){
      if(seg[p-base]||p<5||p==L) continue;
      count++; M=modp?p:p*p;
      int e = R=='w' ? (p%3==1?1:-1) : ((p%8==1||p%8==3)?1:-1);
      u64 n = e==1 ? p-1 : p+1, a,b,c,d;
      rpow(((ga%(long long)M)+M)%M,((gb%(long long)M)+M)%M,n,&a,&b);
      rpow(((ca%(long long)M)+M)%M,((cb%(long long)M)+M)%M,n,&c,&d);
      if(a==c&&b==d) printf("LW %c %lld %lld p=%llu\n",R,ga,gb,(unsigned long long)p);
    }
  }
  fprintf(stderr,"%c %lld+%lld: tested %llu primes in [%llu,%llu)\n",R,ga,gb,(unsigned long long)count,(unsigned long long)lo,(unsigned long long)hi);
}
