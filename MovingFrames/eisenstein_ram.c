/* Phase 174: for squarefree d = 5 mod 8 in (DLO, DHI], factor d by a segmented sieve and print
   d, Eisenstein bit (parity kernel), omega, L = sum over p | d of log r(p), where (Taniguchi-Thorne, partially
   ramified local factors, secondary over main, normalised) r(p) = (1+x)^2 (1-x) (1+1/p+1/p^2) / ((1-p^(-5/3)) (1+1/p)),
   x = p^(-1/3). Usage: ./eram DLO DHI [T]: with T, a fifth column gives the part of L from primes p < T (phase 178);
   T = -3 instead gives the part from primes p = 1 mod 3 (phase 179);
   T = -2 gives instead the sum of p^(-1/3) over p | d (phase 180);
   T = -4 gives instead the sum of log(1+x) in column 5 and of log(1-x) in column 6 (phase 181). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long long ll;
static double lr(double p){ double x = pow(p, -1.0/3); return log((1+x)*(1+x)*(1-x)*(1+1/p+1/(p*p)) / ((1-pow(p,-5.0/3))*(1+1/p))); }
int main(int argc, char**argv){
  ll lo = atoll(argv[1]), hi = atoll(argv[2]), W = hi - lo;
  double T = argc > 3 ? atof(argv[3]) : 0; ll*rem = malloc(W*8); double*L = calloc(W, 8), *Ls = calloc(W, 8), *Lv = calloc(W, 8); char*om = calloc(W, 1), *ok = malloc(W); memset(ok, 1, W);
  for(ll i = 0; i < W; i++) rem[i] = lo + 1 + i;
  ll r = (ll)sqrt((double)hi) + 1; char*cp = calloc(r+1, 1);
  for(ll p = 2; p <= r; p++){ if(cp[p]) continue; for(ll j = p*p; j <= r; j += p) cp[j] = 1;
    double lp = lr((double)p); ll s = ((lo + 1 + p - 1)/p)*p;
    for(ll j = s; j <= hi; j += p){ ll i = j - lo - 1; if(!ok[i]) continue; rem[i] /= p; if(rem[i] % p == 0){ ok[i] = 0; continue; } L[i] += lp; if(T == -4){ double x = pow((double)p, -1.0/3); Ls[i] += log1p(x); Lv[i] += log1p(-x); } else if(T == -2) Ls[i] += pow((double)p, -1.0/3); else if(T > 0 ? p < T : (T == -3 && p % 3 == 1)) Ls[i] += lp; om[i]++; } }
  for(ll d = lo + 1 + ((5 - (lo+1))%8 + 8)%8; d <= hi; d += 8){ ll i = d - lo - 1; if(!ok[i]) continue;
    double Ld = L[i], Lsd = Ls[i], Lvd = Lv[i]; int w = om[i]; if(rem[i] > 1){ Ld += lr((double)rem[i]); if(T == -4){ double x = pow((double)rem[i], -1.0/3); Lsd += log1p(x); Lvd += log1p(-x); } else if(T == -2) Lsd += pow((double)rem[i], -1.0/3); else if(T > 0 ? rem[i] < T : (T == -3 && rem[i] % 3 == 1)) Lsd += lr((double)rem[i]); w++; }
    ll s = (ll)sqrtl((long double)d); while(s*s>d) s--; while((s+1)*(s+1)<=d) s++;
    ll P = 1, Q = 2; int k0 = 1, k1 = 0;
    for(;;){ ll a = (P+s)/Q; int kn = (int)((a&1)*k1 ^ k0); k0 = k1; k1 = kn; P = a*Q - P; Q = (d - P*P)/Q; if(Q==2) break; }
    if(T == -4) printf("%lld %d %d %.6f %.6f %.6f\n", d, k1 == 0, w, Ld, Lsd, Lvd); else if(T != 0) printf("%lld %d %d %.6f %.6f\n", d, k1 == 0, w, Ld, Lsd); else printf("%lld %d %d %.6f\n", d, k1 == 0, w, Ld); }
  return 0; }
