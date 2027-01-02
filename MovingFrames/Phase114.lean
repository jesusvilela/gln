import MovingFrames.Phase94
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # Phase 114 · The square law for every ℓ (inert primes)

Phase 74 proved the square law for g = 2+i. Here g is any Gaussian integer
with gḡ = ℓ, ℓ ≡ 1 mod 4 prime, and p ≡ 7 mod 8 is prime with p ≠ ℓ. A
collision at depth (p+1)/8 means x^{(p²−1)/2} = 1 for x = g mod p (the
pattern of Phase 94's `quartic_inert`). Since x^{p+1} = x·x̄ = ℓ this is
ℓ^{(p−1)/2} = 1: Euler's criterion, then quadratic reciprocity. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

variable {p : ℕ} [hp : Fact p.Prime]

/-- The inert square reduction: depth (p+1)/8 iff x^((p²−1)/2) = 1. -/
theorem square_inert {ℓ : ℕ} [hl : Fact ℓ.Prime] (hp8 : p % 8 = 7) (hpl : p ≠ ℓ)
    (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt)) :
    Coll g ((p : ℤ) : GaussianInt) ((p + 1) / 8) ↔
      mk (p : ℤ) g ^ ((p ^ 2 - 1) / 2) = 1 := by
  have hp3 : p % 4 = 3 := by omega
  have hne : ((p : ℤ) : GaussianInt) ≠ 0 := by
    rw [Int.cast_natCast]; exact_mod_cast hp.out.ne_zero
  have hprime : Prime ((p : ℤ) : GaussianInt) := by
    rw [Int.cast_natCast]; exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have : (Ideal.span {((p : ℤ) : GaussianInt)}).IsPrime := (Ideal.span_singleton_prime hne).2 hprime
  have := charP_mod (p := p)
  set M : ℤ := (p : ℤ)
  set x := mk M g
  have I2 : mk M ⟨0, 1⟩ ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  have inj := (ZMod.castHom (dvd_refl p) (Q M)).injective
  have lz : ((ℓ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp h)
  have l0 : (ℓ : Q M) ≠ 0 := by
    intro h; apply lz; apply inj; rw [map_natCast, map_zero]; exact h
  have xy : x * mk M (star g) = (ℓ : Q M) := by rw [← map_mul, hg, map_natCast]
  have x0 : x ≠ 0 := by intro h; rw [h, zero_mul] at xy; exact l0 xy.symm
  have conv : Coll g M ((p + 1) / 8) ↔
      ∃ u : GaussianIntˣ, mk M (g ^ ((p + 1) / 8) * u) = mk M (star g ^ ((p + 1) / 8)) := by
    unfold Coll
    simp only [mk_eq_iff_dvd]
  rw [conv, coll_iff_pow_four (mk M) I2 g, ← frob_three hp3 g]
  obtain ⟨m, hm⟩ : ∃ m, p = 8 * m + 7 := ⟨p / 8, by omega⟩
  have e1 : 4 * ((p + 1) / 8) = 4 * m + 4 := by omega
  have e2 : (p ^ 2 - 1) / 2 = (4 * m + 4) * (p - 1) := by
    rw [hm]
    have : (8 * m + 7) ^ 2 - 1 = 2 * ((4 * m + 4) * (8 * m + 7 - 1)) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
      rw [show 8 * m + 7 - 1 = 8 * m + 6 by omega]; ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [e1, e2, ← pow_mul, pow_mul]
  show (x ^ p) ^ (4 * m + 4) = x ^ (4 * m + 4) ↔ x ^ ((4 * m + 4) * (p - 1)) = 1
  rw [← pow_mul, mul_comm p (4 * m + 4), pow_mul, pow_mul]
  exact pow_eq_self_iff (pow_ne_zero _ x0) hp.out.one_le

/-- The square law at inert primes, for every ℓ ≡ 1 mod 4 and every g with gḡ = ℓ:
a collision at depth (p+1)/8 iff p is a square mod ℓ. -/
theorem square_law_inert {ℓ : ℕ} [hl : Fact ℓ.Prime] (hl4 : ℓ % 4 = 1) (hp8 : p % 8 = 7)
    (hpl : p ≠ ℓ) (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt)) :
    Coll g ((p : ℤ) : GaussianInt) ((p + 1) / 8) ↔ IsSquare ((p : ℕ) : ZMod ℓ) := by
  have hp3 : p % 4 = 3 := by omega
  rw [square_inert hp8 hpl g hg]
  have hne : ((p : ℤ) : GaussianInt) ≠ 0 := by
    rw [Int.cast_natCast]; exact_mod_cast hp.out.ne_zero
  have hprime : Prime ((p : ℤ) : GaussianInt) := by
    rw [Int.cast_natCast]; exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have : (Ideal.span {((p : ℤ) : GaussianInt)}).IsPrime := (Ideal.span_singleton_prime hne).2 hprime
  have := charP_mod (p := p)
  set M : ℤ := (p : ℤ)
  have inj := (ZMod.castHom (dvd_refl p) (Q M)).injective
  have lz : ((ℓ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp h)
  -- x^((p²−1)/2) = (x^(p+1))^(p/2) = ℓ^(p/2)
  have xp : mk M g ^ (p + 1) = (ℓ : Q M) := by
    rw [pow_succ', frob_three hp3 g, ← map_mul, hg, map_natCast]
  have e : (p ^ 2 - 1) / 2 = (p + 1) * (p / 2) := by
    obtain ⟨m, hm⟩ : ∃ m, p = 8 * m + 7 := ⟨p / 8, by omega⟩
    subst hm
    have h1 : (8 * m + 7) / 2 = 4 * m + 3 := by omega
    have h2 : (8 * m + 7) ^ 2 - 1 = 2 * ((8 * m + 7 + 1) * (4 * m + 3)) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
    rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [e, pow_mul, xp, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hl4 (by omega : p ≠ 2),
    ZMod.euler_criterion p lz]
  constructor
  · intro h; apply inj; rw [map_pow, map_natCast, map_one]; exact h
  · intro h; have := congrArg (ZMod.castHom (dvd_refl p) (Q M)) h
    rw [map_pow, map_natCast, map_one] at this; exact this

/-- The square law at split primes, for every ℓ ≡ 1 mod 4 and every g with gḡ = ℓ:
a collision at depth (p−1)/8 iff p is a square mod ℓ. -/
theorem square_law_split {ℓ : ℕ} [hl : Fact ℓ.Prime] (hl4 : ℓ % 4 = 1) (hp8 : p % 8 = 1)
    (hpl : p ≠ ℓ) (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt)) :
    Coll g ((p : ℤ) : GaussianInt) ((p - 1) / 8) ↔ IsSquare ((p : ℕ) : ZMod ℓ) := by
  have hp1 : p % 4 = 1 := by omega
  obtain ⟨a, b, hab, hπ, pp, hπ', nπ⟩ := pi_setup (p := p) hp1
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
  have I2 : q ⟨0, 1⟩ ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  have step : Coll g ((p : ℤ) : GaussianInt) ((p - 1) / 8) ↔
      ∃ u : GaussianIntˣ, q (g ^ ((p - 1) / 8) * u) = q (star g ^ ((p - 1) / 8)) := by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact (pp ▸ dvd_mul_right π (star π)).trans hu
    · rintro ⟨u, hu⟩
      refine ⟨u, lift_pi_gen hp1 hab pp hπ' nπ u _ (conj_rel g _ u) ?_⟩
      rw [← Ideal.mem_span_singleton]
      exact Ideal.Quotient.eq.mp hu
  have hk : 4 * ((p - 1) / 8) = p / 2 := by omega
  have X2 : X ^ (p / 2) * X ^ (p / 2) = 1 := by
    rw [← pow_add, show p / 2 + p / 2 = p - 1 by omega]; exact fermat X hX
  have ux : IsUnit (X ^ (p / 2)) := (Units.mkOfMulEqOne _ _ X2).isUnit
  have key : X ^ (p / 2) * Y ^ (p / 2) = (ℓ : R) ^ (p / 2) := by rw [← mul_pow, XY]
  rw [step, coll_iff_pow_four q I2 g, hk, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hl4
    (by omega : p ≠ 2), ZMod.euler_criterion p lz]
  show Y ^ (p / 2) = X ^ (p / 2) ↔ _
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
#print axioms square_inert
#print axioms square_law_inert
#print axioms square_law_split
