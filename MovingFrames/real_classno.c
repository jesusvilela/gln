/* Phase 159: narrow class number h+(d) of Q(sqrt d), d = 5 mod 8 squarefree (discriminant D = d), as
   the number of cycles of reduced indefinite forms (a, b, c), b^2 - 4ac = D, |sqrt D - 2|a|| < b < sqrt D,
   under rho. v3(h+) = v3(h) since h+/h is 1 or 2. Prints d, Eisenstein bit, h+, omega(d).
   Build: gcc -O2 -o rcn MovingFrames/real_classno.c -lm; run: ./rcn DLO DHI */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef long long ll;
#define HS (1<<20)
static ll ka[HS], kb[HS]; static int used[HS], stamp=0;
static int find(ll a, ll b, int ins){ uint64_t h=((uint64_t)(a*1000003LL+b)*0x9E3779B97F4A7C15ULL)>>44; h&=HS-1;
  while(used[h]==stamp){ if(ka[h]==a&&kb[h]==b) return (int)h; h=(h+1)&(HS-1); }
  if(ins){ used[h]=stamp; ka[h]=a; kb[h]=b; return (int)h; } return -1; }
static int vis[HS];
static ll isq(ll n){ ll r=(ll)sqrtl((long double)n); while(r*r>n) r--; while((r+1)*(r+1)<=n) r++; return r; }
static ll narrow_h(ll D){
  stamp++; ll s=isq(D); double sd=sqrtl((long double)D); int nf=0;
  static ll la[HS], lb[HS];
  for(ll b=(D&1); b<=s; b+=2){ if(b==0) continue; ll m=(D-b*b)/4; if(m<=0) continue;
    for(ll a=1;a*a<=m;a++){ if(m%a) continue; ll as[2]={a,m/a}; int na=(a*a==m)?1:2;
      for(int t=0;t<na;t++){ ll A=as[t]; if(fabs(sd-2.0*A) < b) { for(int sg=-1;sg<=1;sg+=2){ int h=find(sg*A,b,1); vis[h]=0; la[nf]=sg*A; lb[nf]=b; nf++; } } } } }
  ll cyc=0;
  for(int i=0;i<nf;i++){ int h=find(la[i],lb[i],0); if(vis[h]) continue; cyc++;
    ll a=la[i], b=lb[i];
    for(;;){ int hh=find(a,b,0); if(hh<0){ fprintf(stderr,"non-reduced form reached\n"); exit(1);} if(vis[hh]) break; vis[hh]=1;
      ll c=(b*b-D)/(4*a);      /* rho: (a,b,c) -> (c, b', a') with b' = -b mod 2|c|, sqrt D - 2|c| < b' < sqrt D */
      ll m2=2*llabs(c); ll bp=((-b)%m2+m2)%m2; ll top=s; /* largest b' <= s with b' = -b mod 2|c| */
      bp = bp + ((top-bp)/m2)*m2; if(bp>top) bp-=m2;
      while(bp>top) bp-=m2; if(bp<=0) bp+=m2*((-bp)/m2+1);
      a=c; b=bp; } }
  return cyc; }
static int omega(ll d){ int w=0; for(ll q=2;q*q<=d;q++) if(d%q==0){ w++; while(d%q==0) d/=q; } return w+(d>1); }
int main(int argc,char**argv){
  ll lo=atoll(argv[1]), hi=atoll(argv[2]);
  char*sq=malloc(hi+1); memset(sq,1,hi+1); for(ll k=3;k*k<=hi;k+=2) for(ll j=k*k;j<=hi;j+=k*k) sq[j]=0;
  for(ll d=lo+((5-lo)%8+8)%8; d<=hi; d+=8){ if(!sq[d]) continue;
    ll s=isq(d); ll P=1,Q=2; int k0=1,k1=0;
    for(;;){ ll a=(P+s)/Q; int kn=(int)((a&1)*k1 ^ k0); k0=k1; k1=kn; P=a*Q-P; Q=(d-P*P)/Q; if(Q==2) break; }
    printf("%lld %d %lld %d\n", d, k1==0, narrow_h(d), omega(d)); }
  return 0; }
