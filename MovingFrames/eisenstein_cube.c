/* Phase 165: for squarefree d = 5 mod 8, the fundamental unit eps = (A + B sqrt d)/2 reduced mod
   M = 4*9*7*13 from the continued fraction of (1 + sqrt d)/2 (stop when Q returns to 2; then
   A = 2h - k, B = k). Eisenstein bit: B even. Local cube tests: at 3, eps^8 = 1 mod 9 (3 not dividing d);
   at l = 7, 13 (l not dividing d): eps^((l-1)/3) = 1 if (d/l) = 1, eps^((l^2-1)/3) = 1 if (d/l) = -1.
   Prints counts (n, Eisenstein) per cube flag at 3, 7 and 13. Usage: ./ecube DLO DHI [--list] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long long ll;
#define M 3276LL
typedef struct { ll a, b; } el;   /* a + b sqrt d mod m */
static el mul(el x, el y, ll d, ll m){ el z = { (x.a*y.a + (d%m)*(x.b*y.b%m))%m, (x.a*y.b + x.b*y.a)%m }; return z; }
static el pw(el x, ll e, ll d, ll m){ el r = {1%m, 0}; while(e){ if(e&1) r = mul(r,x,d,m); x = mul(x,x,d,m); e >>= 1; } return r; }
static int isone(el x, ll m){ return x.a == 1%m && x.b == 0; }
static ll inv(ll a, ll m){ for(ll t=1;t<m;t++) if(a*t%m==1) return t; return -1; }
int main(int argc, char**argv){
  ll lo = atoll(argv[1]), hi = atoll(argv[2]); int list = argc > 3;
  char*sq = malloc(hi+1); memset(sq,1,hi+1); for(ll k=3;k*k<=hi;k+=2) for(ll j=k*k;j<=hi;j+=k*k) sq[j]=0;
  ll n[3][2][2] = {{{0}}};   /* [prime index][cube flag][ebit] */
  const ll L[3] = {9, 7, 13};
  for(ll d = lo + ((5-lo)%8+8)%8; d <= hi; d += 8){ if(!sq[d]) continue;
    ll s = (ll)sqrtl((long double)d); while(s*s>d) s--; while((s+1)*(s+1)<=d) s++;
    ll P=1, Q=2, h0=0, h1=1, k0=1, k1=0;
    for(;;){ ll a = (P+s)/Q; ll t = (a%M*h1 + h0)%M; h0=h1; h1=t; t = (a%M*k1 + k0)%M; k0=k1; k1=t;
      P = a*Q - P; Q = (d - P*P)/Q; if(Q==2) break; }
    ll A = ((2*h1 - k1)%M + M)%M, B = k1; int e = (B%2==0);
    int fl[3];
    for(int i=0;i<3;i++){ ll m = L[i], p = (i==0)?3:m; if(d%p==0){ fl[i]=-1; continue; }
      ll i2 = inv(2%m, m); el u = { A%m*i2%m, B%m*i2%m };
      ll ex;
      if(i==0) ex = 8;
      else { ll r = 1; for(ll j=0;j<(p-1)/2;j++) r = r*(d%p)%p; ex = (r==1) ? (p-1)/3 : (p*p-1)/3; }
      fl[i] = isone(pw(u, ex, d, m), m); n[i][fl[i]][e]++; }
    if(list) printf("%lld %d %d %d %d\n", d, e, fl[0], fl[1], fl[2]); }
  if(!list) for(int i=0;i<3;i++) for(int c=0;c<2;c++){ ll N = n[i][c][0]+n[i][c][1];
    printf("l %lld cube %d: %lld d, %lld Eisenstein, share %.4f\n", (i==0)?3LL:L[i], c, N, n[i][c][1], N?(double)n[i][c][1]/N:0); }
  return 0; }
