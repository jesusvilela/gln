/* Phase 166: generalises eisenstein_cube.c. Residues of the continued-fraction convergents are kept mod
   4, 9 and each prime l in LIST; eps = (A + B sqrt d)/2. For l not dividing d the cube condition is
   nontrivial exactly when 3 divides the order of the norm-(+-1) part: l = 1 mod 3 split (test
   eps^((l-1)/3) = 1) or l = 2 mod 3 inert (test eps^((l^2-1)/3) = 1); at 3, eps^8 = 1 mod 9.
   --list prints: d ebit omega has_prime_1mod3 then, per l in {3, LIST}, a flag -1 (trivial or l | d),
   0 (not a cube) or 1 (cube). Usage: ./ecube2 DLO DHI [--seg] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef long long ll;
static const ll LS[] = {5, 7, 11, 13, 17, 19, 31, 37, 43}; enum { NL = 9 };
typedef struct { ll a, b; } el;
static el mul(el x, el y, ll d, ll m){ el z = { (x.a*y.a + (d%m)*(x.b*y.b%m))%m, (x.a*y.b + x.b*y.a)%m }; return z; }
static el pw(el x, ll e, ll d, ll m){ el r = {1%m, 0}; while(e){ if(e&1) r = mul(r,x,d,m); x = mul(x,x,d,m); e >>= 1; } return r; }
static ll inv(ll a, ll m){ for(ll t=1;t<m;t++) if(a*t%m==1) return t; return -1; }
int main(int argc, char**argv){
  ll lo = atoll(argv[1]), hi = atoll(argv[2]);
  int seg = argc > 3 && !strcmp(argv[3], "--seg");   /* phase 168: squarefree sieve on [lo, hi] only; omega, p1 = -1 */
  uint32_t*spf = 0; char*sqw = 0;
  if(!seg){ spf = calloc(hi+1, 4); for(ll i=2;i<=hi;i++) if(!spf[i]) for(ll j=i;j<=hi;j+=i) if(!spf[j]) spf[j]=(uint32_t)i; }
  else { sqw = malloc(hi-lo+1); memset(sqw, 1, hi-lo+1); for(ll k=3; k*k<=hi; k+=2){ ll q=k*k, j=((lo+q-1)/q)*q; for(; j<=hi; j+=q) sqw[j-lo]=0; } }
  ll mods[NL+2]; mods[0] = 4; mods[1] = 9; for(int i=0;i<NL;i++) mods[i+2] = LS[i];
  for(ll d = lo + ((5-lo)%8+8)%8; d <= hi; d += 8){
    int sqf = 1, w = 0, p1 = 0;
    if(seg){ sqf = sqw[d-lo]; w = -1; p1 = -1; }
    else { ll t = d; while(t > 1){ ll q = spf[t]; t /= q; w++; if(q%3==1) p1 = 1; if(t%q==0){ sqf = 0; break; } } }
    if(!sqf) continue;
    ll s = (ll)sqrtl((long double)d); while(s*s>d) s--; while((s+1)*(s+1)<=d) s++;
    ll P=1, Q=2, h0[NL+2], h1[NL+2], k0[NL+2], k1[NL+2];
    for(int i=0;i<NL+2;i++){ h0[i]=0; h1[i]=1; k0[i]=1; k1[i]=0; }
    for(;;){ ll a = (P+s)/Q;
      for(int i=0;i<NL+2;i++){ ll m = mods[i], am = a%m, x = (am*h1[i] + h0[i])%m; h0[i]=h1[i]; h1[i]=x; x = (am*k1[i] + k0[i])%m; k0[i]=k1[i]; k1[i]=x; }
      P = a*Q - P; Q = (d - P*P)/Q; if(Q==2) break; }
    int e = (k1[0]%2 == 0);
    printf("%lld %d %d %d", d, e, w, p1);
    for(int i=1;i<NL+2;i++){ ll m = mods[i], p = (i==1) ? 3 : m; int fl;
      if(d%p==0) fl = -1;
      else { ll A = ((2*h1[i] - k1[i])%m + m)%m, B = k1[i], i2 = inv(2%m, m); el u = { A*i2%m, B*i2%m };
        ll ex = -1;
        if(i==1) ex = 8;
        else { ll r = 1; for(ll j=0;j<(p-1)/2;j++) r = r*(d%p)%p; int split = (r==1);
          if(p%3==1 && split) ex = (p-1)/3; else if(p%3==2 && !split) ex = (p*p-1)/3; }
        if(ex < 0) fl = -1; else { el v = pw(u, ex, d, m); fl = (v.a == 1 && v.b == 0); } }
      printf(" %d", fl); }
    printf("\n"); }
  return 0; }
