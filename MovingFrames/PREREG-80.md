# Pre-registration · phase 80: 463-type primes for other ℓ (measured)

Written 2027-01-01 at 5946a4c59, before any search for ℓ ≠ 5.
For ℓ = 5 the only odd prime p < 4·10⁹ with r(p²) = r(p) is 463. The 1/p
heuristic predicts about Σ 1/p such primes (RAY_DEPTH.md).

Test used: p is exceptional iff the collision holds mod p² at depth
B = (p ∓ 1)/4. This is §70's criterion, proved for ℓ = 5. For other ℓ it
rests on r_ℓ(p) | B < p (proved in §79) and r_ℓ(p) | r_ℓ(p²) | p·r_ℓ(p),
which is proved only for ℓ = 5 (§69) but follows by the same lifting. The
control checks the criterion against a direct computation of r_ℓ(p²) for
p < 3000.

* **P139:** for ℓ ∈ {13, 17, 29, 37, 41}, the total number of
  exceptional primes p < 10⁷ (p ∤ 2ℓ) lies in the central 99% Poisson
  interval for λ = Σ_ℓ Σ_{p<10⁷, p∤2ℓ} 1/p ≈ 12.5.
* **P140 (control):** the same code for ℓ = 5 finds exactly {463}
  below 10⁷.

Kill: P139 outside the interval, P140 failing, or the criterion
disagreeing with the direct computation for some p < 3000.
Control: `wss_split.py`. The exceptional primes will be listed.

## Outcome (recorded after the run)

* **P139 held:** 9 exceptional primes for ℓ ≠ 5, inside [4, 22]
  (λ = 12.49).
* **P140 held:** ℓ = 5 gives exactly [463].
* The criterion agreed with the direct computation for every p < 3000
  and every ℓ.
* For ℓ = 5 the code used g = 1+2i, not 2+i. Since 1+2i = i(2−i), the
  ratio changes to −z⁻¹, which has the same order modulo units.
* check.sh runs the control only to 3000, where it checks the criterion;
  the full run takes about 3 minutes.
