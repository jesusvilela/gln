/* Phase 69 search (Phase 87: optional g = a + b i as argv[3], argv[4];
   default 2 + i; p = l = a^2 + b^2 is skipped). Prints primes p in [lo, hi), p odd, p != 5, with
   r(p^2) = r(p). Test: collision mod p^2 at B = (p - chi(p))/4, i.e.
   (2-i)^B = u (2+i)^B mod p^2 for a unit u. This is exact given the proved
   results: r(p) | B (Phases 65, 67), r(p^2) is r(p) or p r(p) (Phase 69),
   and p r(p) does not divide B < p. Needs p^2 < 2^64, so hi <= 4294967295.
   Build: gcc -O2 -o wss MovingFrames/wss_search.c; run: ./wss 2 10000000 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 M;
static inline u64 mm(u64 a, u64 b){ return (u64)((u128)a*b % M); }
static void cmul(u64*a,u64*b,u64 c,u64 d){ u64 x=(mm(*a,c)+M-mm(*b,d))%M, y=(mm(*a,d)+mm(*b,c))%M; *a=x;*b=y; }
static void gpow(u64 x,u64 y,u64 n,u64*ra,u64*rb){ u64 a=1,b=0; while(n){ if(n&1) cmul(&a,&b,x,y); cmul(&x,&y,x,y); n>>=1;} *ra=a;*rb=b; }
int main(int argc,char**argv){
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  u64 ga=argc>4?strtoull(argv[3],0,10):2, gb=argc>4?strtoull(argv[4],0,10):1, L=ga*ga+gb*gb;
  u64 sq=1; while(sq*sq<hi) sq++;
  char*small=calloc(sq+1,1); for(u64 i=2;i<=sq;i++) if(!small[i]) for(u64 j=i*i;j<=sq;j+=i) small[j]=1;
  const u64 SEG=1<<24; char*seg=malloc(SEG); u64 count=0;
  for(u64 base=lo; base<hi; base+=SEG){
    u64 top=base+SEG<hi?base+SEG:hi; memset(seg,0,top-base);
    for(u64 q=2;q<=sq;q++) if(!small[q]){ u64 s=(base+q-1)/q*q; if(s<q*q) s=q*q; for(u64 j=s;j<top;j+=q) seg[j-base]=1; }
    for(u64 p=base;p<top;p++){
      if(seg[p-base]||p<3||p==L) continue;
      count++; M=p*p;
      u64 B=(p%4==3)?(p+1)/4:(p-1)/4, a,b,c,d;
      gpow(ga%M,gb%M,B,&a,&b); gpow(ga%M,(M-gb%M)%M,B,&c,&d);
      /* units: 1, -1, i, -i applied to (a,b) */
      if((a==c&&b==d)||((M-a)%M==c&&(M-b)%M==d)||((M-b)%M==c&&a==d)||(b==c&&(M-a)%M==d))
        printf("EXCEPTION p=%llu B=%llu\n",(unsigned long long)p,(unsigned long long)B);
    }
  }
  fprintf(stderr,"tested %llu primes in [%llu,%llu)\n",(unsigned long long)count,(unsigned long long)lo,(unsigned long long)hi);
}
