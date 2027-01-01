import MovingFrames.Phase64
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

/-! Phase 65. An upper bound on the ray collision depth at primes p ≡ 3 mod 4.
In ℤ[i]/p, a domain of characteristic p, Frobenius sends 2+i to 2−i. So
t = (2+i)^((p−1)(p+1)/4) has t⁴ = (2+i)^(p²−1) = 1, and t is one of ±1, ±i.
Hence (2+i)^m and (2−i)^m agree up to a unit at m = (p+1)/4. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem charP_mod : CharP (Q (p : ℤ)) p := ⟨fun x => by
  rw [← map_natCast (mk (p : ℤ)) x, ← Int.cast_natCast (R := GaussianInt),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Zsqrtd.intCast_dvd]
  simp only [Zsqrtd.re_intCast, Zsqrtd.im_intCast, dvd_zero, and_true]
  exact Int.natCast_dvd_natCast⟩

theorem coprime_five (h : p ≠ 5) : IsCoprime (p : ℤ) 5 := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have : Nat.Coprime p 5 := (Nat.coprime_primes hp.out Nat.prime_five).mpr h
  exact_mod_cast this

/-- P110: at p ≡ 3 mod 4 the labels of (2+i)^m and (2−i)^m agree at m = (p+1)/4. -/
theorem prime_collision (hp3 : p % 4 = 3) :
    idealLabel (p : ℤ) (fibre.P 0 ^ ((p + 1) / 4)) = idealLabel (p : ℤ) (fibre.P 1 ^ ((p + 1) / 4)) := by
  have := charP_mod (p := p)
  have hne : ((p : ℤ) : GaussianInt) ≠ 0 := by
    rw [Int.cast_natCast]; exact_mod_cast hp.out.ne_zero
  have hprime : Prime ((p : ℤ) : GaussianInt) := by
    rw [Int.cast_natCast]; exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have : (Ideal.span {((p : ℤ) : GaussianInt)}).IsPrime := (Ideal.span_singleton_prime hne).2 hprime
  have h5 : IsCoprime (p : ℤ) 5 := coprime_five (by omega)
  obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
  have hm : (p + 1) / 4 = k + 1 := by omega
  rw [hm]
  set M : ℤ := (p : ℤ) with hM
  obtain ⟨z, hz⟩ : ∃ z, z = v0 ^ (k + 1) := ⟨_, rfl⟩
  have hw : w0 ^ (k + 1) = star z := by rw [w0_pow, hz]
  have P0 : fibre.P 0 ^ (k + 1) = Ideal.span {z} := by rw [hz, ← Ideal.span_singleton_pow]; rfl
  have P1 : fibre.P 1 ^ (k + 1) = Ideal.span {star z} := by
    rw [← hw, ← Ideal.span_singleton_pow]; rfl
  have ux : IsUnit (mk M v0) := unit_mod h5 v0 w0 product
  have uz : IsUnit (mk M z) := by rw [hz, map_pow]; exact ux.pow _
  have us : IsUnit (mk M (star z)) := by
    rw [← hw, map_pow]; exact (unit_mod (M := M) h5 w0 v0 (by rw [mul_comm]; exact product)).pow _
  rw [P0, P1, idealLabel_span _ uz, idealLabel_span _ us, ray_eq_iff]
  -- arithmetic in ℤ[i]/p
  set x := mk M v0
  set I := mk M ⟨0, 1⟩
  have xv : x = 2 + I := by
    rw [show x = mk M (2 + ⟨0, 1⟩) by rfl, map_add, map_ofNat]
  have xw : mk M w0 = 2 - I := by
    rw [show w0 = 2 - ⟨0, 1⟩ by decide, map_sub, map_ofNat]
  have I2 : I ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  have Ip : I ^ p = -I := by
    rw [hk, pow_add, pow_mul, show I ^ 4 = (I ^ 2) ^ 2 by ring, I2]
    rw [show I ^ 3 = I ^ 2 * I by ring, I2]; ring
  have two : (2 : Q M) ^ p = 2 := by
    have h := ZMod.pow_card (2 : ZMod p)
    have := congrArg (ZMod.castHom (dvd_refl p) (Q M)) h
    rwa [map_pow, map_ofNat] at this
  have f1 : x ^ p = mk M w0 := by rw [xv, add_pow_char, two, Ip, xw]; ring
  have f2 : mk M w0 ^ p = x := by rw [xw, sub_pow_char, two, Ip, xv]; ring
  set t := x ^ ((4 * k + 2) * (k + 1))
  have split_pow : x ^ (p * (k + 1)) = x ^ (k + 1) * t := by
    rw [← pow_add]; congr 1; rw [hk]; ring
  have t4 : t ^ 4 = 1 := by
    have e : x ^ (p * p) = x := by rw [pow_mul, f1, f2]
    have e2 : x ^ (p * p) = x * t ^ 4 := by
      rw [← pow_mul, ← pow_succ']; congr 1; rw [hk]; ring
    rw [e2] at e
    exact IsUnit.mul_left_cancel ux (e.trans (mul_one x).symm)
  have fac : (t - 1) * (t + 1) * (t - I) * (t + I) = 0 := by
    linear_combination t4 + (1 - t ^ 2) * I2
  have reach (u : GaussianIntˣ) (hu : mk M (u : GaussianInt) = t) :
      ∃ u : GaussianIntˣ, mk M (z * u) = mk M (star z) := by
    refine ⟨u, ?_⟩
    rw [map_mul, hu, ← hw, hz, map_pow, map_pow, ← f1, ← pow_mul, split_pow]
  rcases mul_eq_zero.mp fac with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact reach 1 (by rw [Units.val_one, map_one]; exact (sub_eq_zero.mp h).symm)
      · exact reach (-1) (by
          rw [Units.val_neg, Units.val_one, map_neg, map_one]; exact (eq_neg_of_add_eq_zero_left h).symm)
    · exact reach unitI (sub_eq_zero.mp h).symm
  · exact reach unitI⁻¹ (by
      rw [show ((unitI⁻¹ : GaussianIntˣ) : GaussianInt) = -⟨0, 1⟩ by decide, map_neg]
      exact (eq_neg_of_add_eq_zero_left h).symm)

/-- So the collision depth at such p is at most (p+1)/4: by Phase 64, p divides one of the four
numbers at that depth. -/
theorem prime_divides (hp3 : p % 4 = 3) :
    let a := (v0 ^ ((p + 1) / 4)).re
    let b := (v0 ^ ((p + 1) / 4)).im
    (p : ℤ) ∣ 2 * a ∨ (p : ℤ) ∣ 2 * b ∨ (p : ℤ) ∣ a + b ∨ (p : ℤ) ∣ a - b :=
  (collide_iff (coprime_five (by omega)) _).mp (prime_collision hp3)

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms prime_collision
#print axioms prime_divides
