/* Phase 156: like eisenstein_h3.c, but h(-3d) by enumerating divisors of m = (b^2 + 3d)/4 from a
   smallest-prime-factor table (m <= d), so d ~ 1e8 is reachable. Output as eisenstein_h3 --list:
   d, Eisenstein bit, h(-3d), omega(d). Build: gcc -O2 -o eh3b MovingFrames/eisenstein_h3b.c -lm;
   run: ./eh3b DLO DHI [--primes] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef long long ll;
static uint32_t*spf;
static ll classno(ll A){ ll h=0;
  for(ll b=(A&1); 3*b*b<=A; b+=2){ ll m=(b*b+A)/4, r=(ll)sqrtl((long double)m); while(r*r>m) r--; while((r+1)*(r+1)<=m) r++;
    ll pr[32]; int ex[32], k=0; ll t=m; while(t>1){ ll q=spf[t]; int e=0; while(t%q==0){ t/=q; e++; } pr[k]=q; ex[k]=e; k++; }
    ll dv[4096]; int nd=1; dv[0]=1;
    for(int i=0;i<k;i++){ int cur=nd; ll pp=1; for(int e=1;e<=ex[i];e++){ pp*=pr[i]; for(int j=0;j<cur;j++){ ll x=dv[j]*pp; if(x<=r && nd<4096) dv[nd++]=x; } } }
    for(int j=0;j<nd;j++){ ll a=dv[j]; if(a<b || a<1) continue; ll c=m/a; if(b==0||a==b||a==c) h+=1; else h+=2; } }
  return h; }
static int omega(ll d){ int w=0; while(d>1){ ll q=spf[d]; w++; while(d%q==0) d/=q; } return w; }
int main(int argc,char**argv){
  ll lo=atoll(argv[1]), hi=atoll(argv[2]); int primes=argc>3&&!strcmp(argv[3],"--primes");   /* phase 157 */
  spf=calloc(hi+1,4); for(ll i=2;i<=hi;i++) if(!spf[i]) for(ll j=i;j<=hi;j+=i) if(!spf[j]) spf[j]=(uint32_t)i;
  for(ll d=lo+((5-lo)%8+8)%8; d<=hi; d+=8){
    if(d%3==0) continue; if(primes && spf[d]!=(uint32_t)d) continue; { ll t=d; int sqf=1; while(t>1){ ll q=spf[t]; t/=q; if(t%q==0){ sqf=0; break; } } if(!sqf) continue; }
    ll s=(ll)sqrtl((long double)d); while(s*s>d) s--; while((s+1)*(s+1)<=d) s++;
    ll P=1,Q=2; int k0=1,k1=0;
    for(;;){ ll a=(P+s)/Q; int kn=(int)((a&1)*k1 ^ k0); k0=k1; k1=kn; P=a*Q-P; Q=(d-P*P)/Q; if(Q==2) break; }
    printf("%lld %d %lld %d\n",d,k1==0,classno(3*d),omega(d));
  }
  return 0; }
