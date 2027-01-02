import MovingFrames.Phase106
import MovingFrames.Phase115

/-! # Phase 116 · Non-squares give unit order 4

If z is not a square in its group, i.e. z^(n/2) ≠ 1 where zⁿ = 1 and 4 ∣ n,
then 4 divides its order ρ. With `coll_least` the unit at the first
collision then has order gcd(ρ, 4) = 4. Combined with `square_all_inert`
this holds at every inert prime p with (ℓ/p) = −1. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

/-- If ρ ∣ 4c and 4 ∤ ρ then ρ ∣ 2c. -/
theorem dvd_half_of_not_four {ρ c : ℕ} (h : ρ ∣ 4 * c) (h4 : ¬ 4 ∣ ρ) : ρ ∣ 2 * c := by
  rw [dvd_mul_iff_div_gcd _ _ _ (by norm_num)] at h
  rw [dvd_mul_iff_div_gcd _ _ _ (by norm_num)]
  have e : Nat.gcd ρ 4 = Nat.gcd ρ 2 := by
    have a4 : Nat.gcd ρ 4 = Nat.gcd (ρ % 4) 4 := by rw [Nat.gcd_comm, Nat.gcd_rec]
    have a2 : Nat.gcd ρ 2 = Nat.gcd (ρ % 4 % 2) 2 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod_of_dvd ρ (by norm_num : 2 ∣ 4)]
    have : ρ % 4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
    have hlt : ρ % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [a4, a2]
    generalize ρ % 4 = r at this hlt ⊢
    interval_cases r <;> simp_all
  rwa [← e]

/-- P190 (a). -/
theorem gcd_four_of_nonsquare {M : Type*} [Monoid M] (z : M) {n : ℕ} (h4 : 4 ∣ n)
    (hz : z ^ n = 1) (hs : z ^ (n / 2) ≠ 1) : Nat.gcd (orderOf z) 4 = 4 := by
  obtain ⟨c, rfl⟩ := h4
  have h : orderOf z ∣ 4 * c := orderOf_dvd_of_pow_eq_one hz
  by_cases h4 : 4 ∣ orderOf z
  · exact Nat.gcd_eq_right h4
  · exfalso; apply hs
    rw [show 4 * c / 2 = 2 * c by omega]
    exact orderOf_dvd_iff_pow_eq_one.mp (dvd_half_of_not_four h h4)

variable {p : ℕ} [hp : Fact p.Prime]

/-- P190 (b): at an inert prime with (ℓ/p) = −1, the order ρ of z = ḡ/g mod p has
gcd(ρ, 4) = 4, so the unit at the first collision has order 4. The inverse of g mod p
is `Ring.inverse`, so no field structure is needed. -/
theorem unit_four_inert {ℓ : ℕ} [hl : Fact ℓ.Prime] (hl4 : ℓ % 4 = 1) (hp3 : p % 4 = 3)
    (hpl : p ≠ ℓ) (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt))
    (hns : ¬ IsSquare ((p : ℕ) : ZMod ℓ)) :
    Nat.gcd (orderOf (mk (p : ℤ) (star g) * Ring.inverse (mk (p : ℤ) g))) 4 = 4 := by
  have hne : ((p : ℤ) : GaussianInt) ≠ 0 := by
    rw [Int.cast_natCast]; exact_mod_cast hp.out.ne_zero
  have hprime : Prime ((p : ℤ) : GaussianInt) := by
    rw [Int.cast_natCast]; exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have : (Ideal.span {((p : ℤ) : GaussianInt)}).IsPrime := (Ideal.span_singleton_prime hne).2 hprime
  have := charP_mod (p := p)
  set M : ℤ := (p : ℤ)
  set x := mk M g
  set y := mk M (star g)
  have lz : ((ℓ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp h)
  have lu : IsUnit (ℓ : Q M) := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) (Q M))]
    exact (IsUnit.mk0 _ lz).map _
  have xy : x * y = (ℓ : Q M) := by rw [← map_mul, hg, map_natCast]
  have xu : IsUnit x := isUnit_of_mul_isUnit_left (xy ▸ lu)
  have yx : y = x ^ p := (frob_three hp3 g).symm
  have xp : x ^ (p + 1) = (ℓ : Q M) := by rw [pow_succ', ← yx, xy]
  have lp : (ℓ : Q M) ^ p = ℓ := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) (Q M)), ← map_pow, ZMod.pow_card]
  have yp : y ^ (p + 1) = (ℓ : Q M) := by rw [yx, ← pow_mul, mul_comm, pow_mul, xp, lp]
  -- (y · x⁻¹)^k = 1 iff y^k = x^k
  have red (k : ℕ) : (y * Ring.inverse x) ^ k = 1 ↔ y ^ k = x ^ k := by
    have xk : IsUnit (x ^ k) := xu.pow k
    rw [mul_pow, Ring.inverse_pow, ← xk.unit_spec, Ring.inverse_unit, Units.mul_inv_eq_one]
  refine gcd_four_of_nonsquare _ (n := p + 1) ⟨(p + 1) / 4, by omega⟩ ?_ ?_
  · rw [red, xp, yp]
  · intro h
    apply hns
    rw [← square_all_inert hl4 hp3 hpl g hg]
    exact (red _).mp h

/-- The split analogue: modulo π, with (ℓ/p) = −1, gcd(ρ, 4) = 4. -/
theorem unit_four_split {ℓ : ℕ} [hl : Fact ℓ.Prime] (hl4 : ℓ % 4 = 1) (hp1 : p % 4 = 1)
    (hpl : p ≠ ℓ) {a b : ℕ} (pp : ((p : ℤ) : GaussianInt) = ⟨a, b⟩ * star ⟨a, b⟩)
    (hπ : Prime (⟨a, b⟩ : GaussianInt)) (g : GaussianInt) (hg : g * star g = (ℓ : GaussianInt))
    (hns : ¬ IsSquare ((p : ℕ) : ZMod ℓ)) :
    Nat.gcd (orderOf (Ideal.Quotient.mk (Ideal.span {(⟨a, b⟩ : GaussianInt)}) (star g) *
      Ring.inverse (Ideal.Quotient.mk (Ideal.span {(⟨a, b⟩ : GaussianInt)}) g))) 4 = 4 := by
  set π : GaussianInt := ⟨a, b⟩ with hπdef
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  set R := GaussianInt ⧸ Ideal.span {π}
  set q := Ideal.Quotient.mk (Ideal.span {π})
  have hc : CharP R p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast q, ← Int.cast_natCast (R := GaussianInt),
      pp, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have lz : ((ℓ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp h)
  have lu : IsUnit (ℓ : R) := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) R)]
    exact (IsUnit.mk0 _ lz).map _
  set x := q g
  set y := q (star g)
  have xy : x * y = (ℓ : R) := by rw [← map_mul, hg, map_natCast]
  have xu : IsUnit x := isUnit_of_mul_isUnit_left (xy ▸ lu)
  have yu : IsUnit y := isUnit_of_mul_isUnit_right (xy ▸ lu)
  have fermat (z : R) (hz : IsUnit z) : z ^ (p - 1) = 1 := by
    have e := frob_fix hp1 z
    rw [show p = (p - 1) + 1 by omega, pow_succ] at e
    exact hz.mul_left_cancel (by rw [mul_comm] at e; rw [e, mul_one])
  have red (k : ℕ) : (y * Ring.inverse x) ^ k = 1 ↔ y ^ k = x ^ k := by
    have xk : IsUnit (x ^ k) := xu.pow k
    rw [mul_pow, Ring.inverse_pow, ← xk.unit_spec, Ring.inverse_unit, Units.mul_inv_eq_one]
  refine gcd_four_of_nonsquare _ (n := p - 1) ⟨(p - 1) / 4, by omega⟩ ?_ ?_
  · rw [red, fermat x xu, fermat y yu]
  · intro h
    apply hns
    rw [← square_all_split hl4 hp1 hpl pp hπ g hg]
    exact (red _).mp h

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms gcd_four_of_nonsquare
#print axioms unit_four_inert
#print axioms unit_four_split
