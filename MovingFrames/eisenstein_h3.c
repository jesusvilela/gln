/* Phase 153: Eisenstein bit of d (parity kernel of eisenstein_fast.c) against 3 | h(-3d), the class
   number of the imaginary field Q(sqrt(-3d)) (reduced forms), for squarefree d = 5 mod 8 with 3 not
   dividing d, so -3d is a fundamental discriminant. Scholz: r3(Q(sqrt d)) and r3(Q(sqrt -3d)) differ by
   at most 1. Build: gcc -O2 -o eh3 MovingFrames/eisenstein_h3.c -lm; run: ./eh3 DLO DHI [--list] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long long ll;
static ll classno(ll D){ /* D < 0 fundamental: count reduced forms */
  ll h=0, A=-D;
  for(ll b=(A&1); 3*b*b<=A; b+=2){ ll m=(b*b+A)/4;
    for(ll a=(b>1?b:1); a*a<=m; a++){ if(m%a) continue; ll c=m/a; if(c<a) continue;
      if(b==0 || a==b || a==c) h+=1; else h+=2; } }
  return h; }
static int omega(ll d){ int w=0; for(ll q=2;q*q<=d;q++) if(d%q==0){ w++; while(d%q==0) d/=q; } return w+(d>1); }
int main(int argc,char**argv){
  ll lo=atoll(argv[1]), hi=atoll(argv[2]); int list=argc>3;
  char*sq=malloc(hi+1); memset(sq,1,hi+1);
  for(ll k=3;k*k<=hi;k+=2) for(ll j=k*k;j<=hi;j+=k*k) sq[j]=0;
  ll n[8][2]={{0}}, e[8][2]={{0}}; double S[8][2]={{0}};
  for(ll d=lo+((5-lo)%8+8)%8; d<=hi; d+=8){
    if(!sq[d] || d%3==0) continue;
    ll s=(ll)sqrtl((long double)d); while(s*s>d) s--; while((s+1)*(s+1)<=d) s++;
    ll P=1,Q=2; int k0=1,k1=0;
    for(;;){ ll a=(P+s)/Q; int kn=(int)((a&1)*k1 ^ k0); k0=k1; k1=kn; P=a*Q-P; Q=(d-P*P)/Q; if(Q==2) break; }
    ll h=classno(-3*d); int t=(h%3==0), w=omega(d); if(w>7) w=7;
    n[w][t]++; e[w][t]+=(k1==0); S[w][t]+=pow((double)d,-1.0/6);
    if(list) printf("%lld %d %lld %d\n",d,k1==0,h,w);
  }
  for(int w=1;w<8;w++) for(int t=0;t<2;t++) if(n[w][t]) printf("omega %d, 3|h(-3d) %d: %lld d, %lld Eisenstein, S = %.6f\n",w,t,n[w][t],e[w][t],S[w][t]);
  return 0; }
