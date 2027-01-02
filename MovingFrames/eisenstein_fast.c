/* Phase 148: Eisenstein discriminants by parity. For omega = (1 + sqrt d)/2 with continued-fraction
   states (P + sqrt d)/Q, (2h - k)^2 - d k^2 = +-2 Q_{n+1}; the fundamental unit eps_d = (2h - k + k sqrt d)/2
   is reached the first time Q = 2 again, and d is Eisenstein iff k is even. Only k mod 2 is tracked.
   Prints per-range: count of squarefree d = 5 mod 8, Eisenstein count, and S = sum d^(-1/6).
   Build: gcc -O2 -o eis MovingFrames/eisenstein_fast.c -lm; run: ./eis DLO DHI [--list|--primes] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long long ll;
int main(int argc,char**argv){
  ll lo=atoll(argv[1]), hi=atoll(argv[2]); int list=argc>3&&!strcmp(argv[3],"--list"), primes=argc>3&&!strcmp(argv[3],"--primes"), byomega=argc>3&&!strcmp(argv[3],"--omega");  /* phase 150: --omega */  /* phase 149: --primes */
  char*sq=malloc(hi+1); memset(sq,1,hi+1);
  if(primes){ for(ll k=2;k*k<=hi;k++) if(sq[k]) for(ll j=k*k;j<=hi;j+=k) sq[j]=0; }
  else for(ll k=3;k*k<=hi;k+=2) for(ll j=k*k;j<=hi;j+=k*k) sq[j]=0;
  ll n=0,e=0; double S=0;
  unsigned char*om=0; ll on[16]={0}, oe[16]={0}; double oS[16]={0};
  ll nn[16][2]={{0}}, ne[16][2]={{0}}; double nS[16][2]={{0}};
  unsigned char*sc=0; ll cn[16][5]={{0}}, ce[16][5]={{0}}; double cS[16][5]={{0}};
  if(byomega){ om=calloc(hi+1,1); sc=calloc(hi+1,1);   /* phase 151: class of the smallest prime factor */
    for(ll q=2;q<=hi;q++) if(!om[q]) { unsigned char c = q==3?1 : q<=100?2 : q<=1000?3 : 4;
      for(ll j=q;j<=hi;j+=q){ if(!om[j]) sc[j]=c; om[j]++; } } }
  for(ll d=lo+((5-lo)%8+8)%8; d<=hi; d+=8){
    if(!sq[d]) continue;
    ll s=(ll)sqrtl((long double)d); while(s*s>d) s--; while((s+1)*(s+1)<=d) s++;
    ll P=1,Q=2; int k0=1,k1=0; /* k mod 2 */
    int it=0;
    for(;;){ ll a=(P+s)/Q; int kn=(int)((a&1)*k1 ^ k0); k0=k1; k1=kn; P=a*Q-P; Q=(d-P*P)/Q; it++; if(Q==2) break; }
    int neg = it & 1;   /* phase 152: N(eps_d) = -1 iff the step count is odd (checked against the exact script) */
    n++; e+= (k1==0); S+=pow((double)d,-1.0/6);
    if(byomega){ int w=om[d]<15?om[d]:15; double t=pow((double)d,-1.0/6); on[w]++; oe[w]+=(k1==0); oS[w]+=t; cn[w][sc[d]]++; ce[w][sc[d]]+=(k1==0); cS[w][sc[d]]+=t; nn[w][neg]++; ne[w][neg]+=(k1==0); nS[w][neg]+=t; }
    if(list) printf("%lld %d %d\n",d,k1==0,neg);
  }
  printf("range %lld..%lld: %lld d, %lld Eisenstein, S = %.6f\n",lo,hi,n,e,S);
  if(byomega) for(int w=1;w<16;w++) if(on[w]) printf("  omega %d: %lld d, %lld Eisenstein, S = %.6f\n",w,on[w],oe[w],oS[w]);
  if(byomega) for(int w=1;w<16;w++) for(int g=0;g<2;g++) if(nn[w][g]) printf("  omega %d, norm %s: %lld d, %lld Eisenstein, S = %.6f\n",w,g?"-1":"+1",nn[w][g],ne[w][g],nS[w][g]);
  if(byomega) for(int w=1;w<16;w++) for(int c=1;c<5;c++) if(cn[w][c]) printf("  omega %d, smallest factor class %d: %lld d, %lld Eisenstein, S = %.6f\n",w,c,cn[w][c],ce[w][c],cS[w][c]);
  return 0;
}
