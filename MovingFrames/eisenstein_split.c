/* Phase 171: for squarefree d = 5 mod 8, 3 not dividing d... (3 | d allowed), omega(d) = 2, N(eps) = +1:
   eps = (A + B sqrt d)/2 with A reduced mod d along the continued fraction of (1 + sqrt d)/2; the genus
   split d1 = gcd(A - 2, d), d2 = d / d1. Prints d, Eisenstein bit, d1 mod 8, d2 mod 8 (d1 < d2 not imposed).
   N(eps) = -1 iff the number of steps until Q returns to 2 is odd. Usage: ./esplit DLO DHI */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef long long ll;
static ll gcd(ll a, ll b){ while(b){ ll t = a%b; a = b; b = t; } return a; }
int main(int argc, char**argv){
  ll lo = atoll(argv[1]), hi = atoll(argv[2]);
  uint32_t*spf = calloc(hi+1, 4); for(ll i=2;i<=hi;i++) if(!spf[i]) for(ll j=i;j<=hi;j+=i) if(!spf[j]) spf[j]=(uint32_t)i;
  for(ll d = lo + ((5-lo)%8+8)%8; d <= hi; d += 8){
    ll p = spf[d], q = d/p; if(q == p || spf[q] != q) continue;      /* d = p q, distinct primes */
    ll s = (ll)sqrtl((long double)d); while(s*s>d) s--; while((s+1)*(s+1)<=d) s++;
    ll P=1, Q=2, h0=0, h1=1, k0=1, k1=0, steps = 0; int kb0 = 1, kb1 = 0;
    for(;;){ ll a = (P+s)/Q; ll am = a % d;
      ll x = (ll)(((__int128)am*h1 + h0) % d); h0 = h1; h1 = x; x = (ll)(((__int128)am*k1 + k0) % d); k0 = k1; k1 = x;
      int kn = (int)((a&1)*kb1 ^ kb0); kb0 = kb1; kb1 = kn;
      P = a*Q - P; Q = (d - P*P)/Q; steps++; if(Q==2) break; }
    if(steps & 1) continue;                                              /* N(eps) = -1 */
    ll A = ((2*h1 - k1) % d + d) % d; ll d1 = gcd(((A - 2) % d + d) % d, d); if(d1 == 0) d1 = d;
    printf("%lld %d %lld %lld\n", d, kb1 == 0, d1 % 8, (d/d1) % 8); }
  return 0; }
