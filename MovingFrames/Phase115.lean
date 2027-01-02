import MovingFrames.Phase94
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # Phase 115 · The square law at every odd prime

z = ḡ/g is a square in its cyclic group of order p − ε exactly when
z^((p−ε)/2) = 1. For every prime ℓ ≡ 1 mod 4, every g with gḡ = ℓ and
every odd prime p ≠ ℓ, this holds iff p is a square mod ℓ. Unlike
Phase 114, no condition 8 ∣ p ∓ 1 is needed. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

variable {p : ℕ} [hp : Fact p.Prime]

/-- Inert primes: ḡ^((p+1)/2) ≡ g^((p+1)/2) mod p iff p is a square mod ℓ. -/
theorem square_all_inert {ℓ : ℕ} [hl : Fact ℓ.Prime] (hl4 : ℓ % 4 = 1) (hp3 : p % 4 = 3)
    (hpl : p ≠ ℓ) (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt)) :
    mk (p : ℤ) (star g) ^ ((p + 1) / 2) = mk (p : ℤ) g ^ ((p + 1) / 2) ↔
      IsSquare ((p : ℕ) : ZMod ℓ) := by
  have hne : ((p : ℤ) : GaussianInt) ≠ 0 := by
    rw [Int.cast_natCast]; exact_mod_cast hp.out.ne_zero
  have hprime : Prime ((p : ℤ) : GaussianInt) := by
    rw [Int.cast_natCast]; exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have : (Ideal.span {((p : ℤ) : GaussianInt)}).IsPrime := (Ideal.span_singleton_prime hne).2 hprime
  have := charP_mod (p := p)
  set M : ℤ := (p : ℤ)
  set x := mk M g
  have inj := (ZMod.castHom (dvd_refl p) (Q M)).injective
  have lz : ((ℓ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp h)
  have l0 : (ℓ : Q M) ≠ 0 := by
    intro h; apply lz; apply inj; rw [map_natCast, map_zero]; exact h
  have xy : x * mk M (star g) = (ℓ : Q M) := by rw [← map_mul, hg, map_natCast]
  have x0 : x ≠ 0 := by intro h; rw [h, zero_mul] at xy; exact l0 xy.symm
  have xp : x ^ (p + 1) = (ℓ : Q M) := by
    rw [pow_succ', frob_three hp3 g, ← map_mul, hg, map_natCast]
  have hk : p / 2 + 1 = (p + 1) / 2 := by omega
  -- Y^k = X^k with Y = X^p, k = (p+1)/2, iff X^((p−1)k) = 1 iff ℓ^(p/2) = 1
  rw [← frob_three hp3 g, ← pow_mul, mul_comm, pow_mul, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hl4
    (by omega : p ≠ 2), ZMod.euler_criterion p lz]
  have key : (x ^ ((p + 1) / 2)) ^ p = x ^ ((p + 1) / 2) ↔ (ℓ : Q M) ^ (p / 2) = 1 := by
    rw [pow_eq_self_iff (pow_ne_zero _ x0) hp.out.one_le, ← pow_mul, ← xp, ← pow_mul]
    congr! 2
    obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by omega⟩
    subst hm
    rw [show (4 * m + 3 + 1) / 2 = 2 * m + 2 by omega, show (4 * m + 3) / 2 = 2 * m + 1 by omega,
      show 4 * m + 3 - 1 = 4 * m + 2 by omega]
    ring
  rw [key]
  constructor
  · intro h; apply inj; rw [map_pow, map_natCast, map_one]; exact h
  · intro h; have := congrArg (ZMod.castHom (dvd_refl p) (Q M)) h
    rw [map_pow, map_natCast, map_one] at this; exact this

/-- Split primes: ḡ^((p−1)/2) ≡ g^((p−1)/2) mod π iff p is a square mod ℓ. -/
theorem square_all_split {ℓ : ℕ} [hl : Fact ℓ.Prime] (hl4 : ℓ % 4 = 1) (hp1 : p % 4 = 1)
    (hpl : p ≠ ℓ) {a b : ℕ} (pp : ((p : ℤ) : GaussianInt) = ⟨a, b⟩ * star ⟨a, b⟩)
    (hπ : Prime (⟨a, b⟩ : GaussianInt)) (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt)) :
    Ideal.Quotient.mk (Ideal.span {(⟨a, b⟩ : GaussianInt)}) (star g) ^ ((p - 1) / 2) =
        Ideal.Quotient.mk (Ideal.span {(⟨a, b⟩ : GaussianInt)}) g ^ ((p - 1) / 2) ↔
      IsSquare ((p : ℕ) : ZMod ℓ) := by
  set π : GaussianInt := ⟨a, b⟩ with hπdef
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  set R := GaussianInt ⧸ Ideal.span {π}
  set q := Ideal.Quotient.mk (Ideal.span {π})
  have hc : CharP R p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast q, ← Int.cast_natCast (R := GaussianInt),
      pp, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have inj := (ZMod.castHom (dvd_refl p) R).injective
  have lz : ((ℓ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp h)
  have l0 : (ℓ : R) ≠ 0 := by
    intro h; apply lz; apply inj; rw [map_natCast, map_zero]; exact h
  set X := q g
  set Y := q (star g)
  have XY : X * Y = (ℓ : R) := by rw [← map_mul, hg, map_natCast]
  have hX : X ≠ 0 := by intro h; rw [h, zero_mul] at XY; exact l0 XY.symm
  have fermat (x : R) (hx : x ≠ 0) : x ^ (p - 1) = 1 := by
    have e := frob_fix hp1 x
    rw [show p = (p - 1) + 1 by omega, pow_succ] at e
    exact mul_left_cancel₀ hx (by rw [mul_comm] at e; rw [e, mul_one])
  have hk : (p - 1) / 2 = p / 2 := by omega
  have X2 : X ^ (p / 2) * X ^ (p / 2) = 1 := by
    rw [← pow_add, show p / 2 + p / 2 = p - 1 by omega]; exact fermat X hX
  have ux : IsUnit (X ^ (p / 2)) := (Units.mkOfMulEqOne _ _ X2).isUnit
  have key : X ^ (p / 2) * Y ^ (p / 2) = (ℓ : R) ^ (p / 2) := by rw [← mul_pow, XY]
  rw [hk, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hl4 (by omega : p ≠ 2),
    ZMod.euler_criterion p lz]
  constructor
  · intro e
    apply inj; rw [map_pow, map_natCast, map_one, ← key, e, X2]
  · intro e
    have e' : (ℓ : R) ^ (p / 2) = 1 := by
      have := congrArg (ZMod.castHom (dvd_refl p) R) e
      rwa [map_pow, map_natCast, map_one] at this
    rw [e', ← X2] at key
    exact ux.mul_left_cancel key

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms square_all_inert
#print axioms square_all_split
