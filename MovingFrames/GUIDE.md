# Reading guide

One hundred short cycles are hard to review in order. This page says what
the programme proves, which files carry it, and where to be sceptical.
The [README](README.md) is the full chronological record.

## The results

K is a field. All are checked by Lean with only propext, Classical.choice
and Quot.sound.

| Result | Statement | Lean |
|---|---|---|
| **Orbits and partitions (start here)** | K algebraically closed, 2 ≠ 0: nilpotent orbits of O(G), respectively Sp(G), correspond to partitions of n whose even, respectively odd, parts have even multiplicity | [`orthogonal_orbits`, `symplectic_orbits`](Phase60.lean) |
| Orbits that split | 2 ≠ 0, any invertible symmetric G, n ≥ 1: some O(G)-conjugate of N is not SO(G)-conjugate to it iff all parts of its type are even | [`orbit_splits_iff`](Phase61.lean) |
| Nilpotents up to GL | N, N′ nilpotent on a finite-dimensional space are conjugate iff dim ker Nᵐ = dim ker N′ᵐ for all m | [`nilpotent_classification`](Phase50.lean) |
| Jordan bases | every nilpotent has one | [`exists_jordan`](Phase49.lean) |
| Nilpotents up to O(G), Sp(G) | the same criterion, for K algebraically closed with 2 ≠ 0 | [`isometry_classification`](Phase51.lean), [`symplectic_classification`](Phase54.lean) |
| Splitting under SO(2n) | for the split form and 2 ≠ 0, N is not SO-conjugate to its reflection iff all its Jordan chains have even length | [`splits_iff`](Phase52.lean) |
| The same, for any form | for G symmetric and invertible and 2 ≠ 0, every isometry commuting with N has determinant 1 iff N has no odd Jordan block, written as an identity of kernel dimensions | [`centralizer_det_one_iff`](Phase55.lean) |
| Block multiplicities | for 2 ≠ 0, a nilpotent has an even number of Jordan blocks of each even size (G symmetric) or of each odd size (G alternating) | [`orthogonal_multiplicity`, `symplectic_multiplicity`](Phase57.lean) |
| Which Jordan types occur | those parities are the only restriction: for every form if K is algebraically closed, otherwise for a form chosen to fit | [`orthogonal_types`, `symplectic_types`](Phase59.lean), [`orthogonal_type_iff`, `symplectic_type_iff`](Phase58.lean) |
| Alternating matrices | odd size gives determinant 0 over any commutative ring; the rank is even over any field, characteristic 2 included | [`det_eq_zero_of_odd`, `even_rank`](Phase62.lean) |
| Star operator | C_n(X) S = det X · S C_n(X) for isometries X of a form G with G² = 1, over any commutative ring | [`star_commute`](Phase33.lean) |
| Depth bound is sharp | the separation depth of Phase 21 is attained for infinitely many moduli | [`sharp_unbounded`, `depth_exact`](Phase63.lean) |
| Which moduli are tight | the bound is attained iff M divides 2a, 2b, a+b or a−b, where (2+i)^(B+1) = a+bi | [`tight_iff`, `collide_iff`](Phase64.lean) |
| Ray depth at primes | r(p) divides (p+1)/4 for p ≡ 3 mod 4 and (p−1)/4 for p ≡ 1 mod 4, p ≠ 5 | [`prime_collision`](Phase65.lean), [`prime_collision_one`](Phase67.lean) |
| Depth is an order | collisions happen exactly at multiples of orderOf(label(2+i)/label(2−i)) | [`collide_order`, `order_dvd_prime`](Phase66.lean) |
| Depth over coprime moduli | lcm(r(M), r(N)) divides r(MN), which divides 4·lcm | [`order_mul`](Phase68.lean) |
| Prime powers | r(p) ∣ r(p^(k+1)) ∣ p^k r(p); equality fails at 463, where r(463) = r(463²) = 116 | [`order_prime_pow`, `exceptional_463`](Phase69.lean) |
| Exceptional-prime test | r(p²) = r(p) iff p² divides 2a, 2b, a+b or a−b at depth (p ∓ 1)/4 | [`exceptional_iff_three`, `exceptional_iff_one`](Phase70.lean) |
| Step law at prime powers | r(p^k) ∣ r(p^(k+1)) ∣ p·r(p^k) for k ≥ 1 | [`order_step`](Phase71.lean) |
| Exact steps after the first | r(p²) = p·r(p) ⇒ r(p^(k+1)) = p^k·r(p); r(463^(k+2)) = 463^k·116 | [`all_steps`, `depth_463`](Phase72.lean) |
| Square law | 8 ∣ p ∓ 1 ⇒ (r(p) ∣ (p ∓ 1)/8 ⟺ p ≡ ±1 mod 5) | [`square_law_seven`, `square_law_one`](Phase74.lean) |
| Exact coprime factor | r(MN) = lcm(r(M), r(N)) · ord(u_M/u_N) | [`order_mul_exact`](Phase76.lean) |
| Square law, any split ℓ | g ḡ = ℓ, 8 ∣ p ∓ 1: collision at (p ∓ 1)/8 ⟺ ℓ square mod p | [`gen_square_law_seven`, `gen_square_law_one`](Phase78.lean) |
| Depth bound, any split ℓ | g^B u ≡ ḡ^B mod p at B = (p ∓ 1)/4 | [`gen_bound_three`, `gen_bound_one`](Phase79.lean) |
| Exceptional criterion, any split ℓ | collision mod p² at B ⟺ collision depths mod p and p² coincide | [`gen_exceptional_iff`](Phase81.lean) |
| Lucas link | (g − ḡ) U_n = g^n − ḡ^n; p² ∣ U_n gives a collision mod p² | [`lucas_identity`, `lucas_coll`](Phase84.lean) |
| Lucas–Wieferich equivalence | p² ∣ U_{p−ε} ⟺ collision mod p² at (p ∓ 1)/4 | [`lucas_wieferich_iff`](Phase85.lean) |
| Inert quartic reduction | collision at (p+1)/16 ⟺ g^{(p²−1)/4} ≡ 1 mod p | [`quartic_inert`](Phase94.lean) |
| Split quartic reduction | collision at (p−1)/16 ⟺ g^{(p−1)/4} ≡ ḡ^{(p−1)/4} mod π | [`quartic_split`](Phase95.lean) |
| Recovery at 2+i | *if* the twisted tails agree for every ray character mod M, for local data of bounded degree, the chain counts at 2+i agree | [`rayChar_count`](Phase53.lean) |

The last row is conditional. Its hypotheses, `LocalData` and the `SameTail`
comparisons, are inputs that nothing here derives. [Phase 56](Phase56.lean)
shows that they can be satisfied for every chain list
(`hypotheses_satisfiable`), and that the untwisted comparison alone would
not be enough (`untwisted_insufficient`). The result is not progress on
global Langlands for GLₙ, and it does not touch `Challenge.lean`.

## Shortest path through the code

* **Linear algebra:** 48, 49, 50 (Jordan bases, then classification), then
  51 (`isometry_of_conj`), 52 (`splits_iff`) and 55, which restates 52 for
  every form. Phase 54 is a variant of 51. Phases 57 to 59 say
  which Jordan types occur, 60 puts the orbit theorem in one statement,
  and 61 says which orbits split. Phase 62 stands alone.
* **Lagrangian L(N), used by 52:** 39 and 40.
* **Arithmetic:** 18 to 24, then 53, which replaces the label convention
  of 23, and 63–66, which show the depth bound is sharp, say
  exactly when, identify the depth as a group order, and bound it from
  above at every prime other than 2 and 5 (65–67), relate it across
  coprime moduli (68), and at prime powers (69–72), where 463 is exceptional; a square law (73–74)
  explains how often the prime bound is attained. [RAY_DEPTH.md](RAY_DEPTH.md)
  summarises 63–100 in one page. These build on the recovery machinery of 07 to 17.

## Superseded as results

Phases 26, 35, 36, 43 to 47 and `very_even_splits` in 51 prove splittings
of particular nilpotents or classes, or build the witnesses for them. `splits_iff` covers the splittings
over fields. They remain because later files import some of their lemmas,
because several hold over commutative rings, and as a record of the route.
Phase 38 is a measurement whose Lagrangian claim 52 later proves (the
family parity is used nowhere).

## Where to be sceptical

* **Statements, not proofs.** Lean checks the proofs. Whether the
  statements mean what they should is a human check. The theorems of
  Phases 60 and 61 use only Mathlib's vocabulary, so start there. So do
  `nilpotent_classification`, `isometry_classification` and
  `centralizer_det_one_iff`. `splits_iff`
  also uses `split`, `Pm` and `IsJordan`; `split_eq_JD` identifies `split`
  with Mathlib's type D form. The arithmetic row depends on `LocalData` and
  `SameTail`. Phase 56 tests these for consistency, with weights built by
  hand. It does not show that automorphic data satisfy them.
* **Controls are not proofs.** Most use a method independent of the Lean
  argument. `jordan_control.py` does not: it runs the same construction.
* **Novelty.** The classification and splitting theorems are classical.
  What is new here is at most the formalization. See the next section.
* **Authorship.** Proofs, controls and text were written by an AI
  assistant working in pre-registered cycles. One external review was
  received, at a5ee852, before Phase 32. Nothing later has been reviewed.

## Related formalizations

From a text search of the pinned Mathlib (d13f23b7) and six web searches
on 2027-01-01. This is not a systematic survey. The entries below were
read as search summaries, not checked in their sources.

* **Jordan form.** Formalized before, in other systems.
  [Isabelle's AFP](https://www.isa-afp.org/entries/Jordan_Normal_Form.html)
  has existence over the complex numbers and uniqueness, and a
  [Coq/MathComp paper](https://core.ac.uk/download/49826065.pdf) treats
  Frobenius and Jordan forms. The pinned Mathlib has no Jordan form: its
  undergraduate list links to Wikipedia for it. It is also posed as a
  [Lean evaluation problem](https://lean-lang.org/eval/problems/jordan_normal_form/).
  `exists_jordan` covers only the nilpotent case, over any field.
* **Cauchy–Binet.** Already in Lean 4 outside Mathlib, in the
  [algebraic combinatorics project](https://faabian.github.io/algebraic-combinatorics/docs/AlgebraicCombinatorics/CauchyBinet.html).
  Phase 31 proves it by another route, through exterior powers.
* **Alternating matrices.** The same project appears to have the odd-size
  determinant for skew matrices when 2 ≠ 0
  ([Pfaffian page](https://faabian.github.io/algebraic-combinatorics/docs/AlgebraicCombinatorics/Extra/Pfaffian.html)).
  No formalization of Phase 62's two statements in full generality was
  found.
* **Nilpotents under O, Sp and SO.** One search found no formalization
  of the orthogonal or symplectic classification, or of the very even
  splitting. That is weak evidence of absence.

## Checking it

`lake env bash MovingFrames/check.sh` from the repository root compiles
every phase with warnings as errors, prints the axioms and runs the
controls. CI runs the same script.
