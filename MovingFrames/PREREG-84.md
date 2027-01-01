# Pre-registration · phase 84: the Lucas link in Lean

Written 2027-01-01 at efb7ed127, before the proof. §83 related the
exceptional primes to Lucas–Wieferich primes by an unformalised argument.

* **P144:** define U(P, Q) over ℤ (U₀ = 0, U₁ = 1, U_{n+2} = P U_{n+1} − Q U_n).
  For g = a+bi with P = 2a, Q = a²+b²: (g − ḡ)·U_n = g^n − ḡ^n in ℤ[i];
  and for an odd prime p ∤ b, p^k | U_n iff p^k | g^n − ḡ^n.
* **P145:** hence a Lucas–Wieferich-type divisibility p² | U_n gives a
  collision mod p² at depth n (with u = 1).

Scope: the converse (a collision with a unit u ≠ 1 implies a
Lucas condition at some multiple of n) is not attempted.
Kill: P144 needs more than p ∤ 2b.

## Outcome (recorded after the run)

* **P144 held** with p odd and p ∤ b, as stated.
* **P145 held:** `lucas_coll`, plus the check `lucas_463`.
* Failed compiles: two. The norm identity needed `sq`, the recursion
  step needed an explicit `show` before rewriting, and an over-built
  coprimality term was replaced by `Irreducible.coprime_iff_not_dvd`.
  Then one linter complaint about `<;>`.
