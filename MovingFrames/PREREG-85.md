# Pre-registration · phase 85: the Lucas–Wieferich equivalence

Written 2027-01-01 at 53ac21254, before the proof. §84 proved
p² | U_n ⇒ collision mod p² at depth n. This cycle proves the converse
and the full equivalence.

* **P146:** for g = a+bi with g·ḡ = ℓ prime, an odd prime p ≠ ℓ with
  p ∤ b, and 0 < B < p with a collision mod p at depth B:
  p² | U_{4B}(2a, ℓ) iff there is a collision mod p² at depth B.
  With B = (p ∓ 1)/4 (Phase 79), 4B = p − ε: the exceptional primes are
  exactly the Lucas–Wieferich primes with p ∤ b.
  Route: (⇐) raise to the 4th power, since u⁴ = 1. (⇒) 4B and p·B are
  collision depths mod p², and gcd(4B, pB) = B.

Kill: extra hypotheses needed.

## Outcome (recorded after the run)

* **P146 held, with fewer hypotheses:** the bounds 0 < B < p were
  unused (gcd(4B, pB) = B for every B when p is odd) and were removed.
* Failed compiles: one, the unused-variable linter. Standard axioms only.
