import Mathlib

/-!
# Phase 190 · half-integer units cube into ℤ[√d]

For d ≡ 5 mod 8 and x, y odd, ((x + y√d)/2)³ has integer coordinates
((x³ + 3xy²d)/8, (3x²y + y³d)/8), while its square ((x² + dy²)/4, xy/2) does not:
the class of (x + y√d)/2 in (O_K/2O_K)* has order exactly 3, so the unit index
[O_K* : ℤ[√d]*] is 1 or 3.
-/

namespace MovingFrames

private lemma odd_mod8 {x : ℤ} (hx : x % 2 = 1) : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega

private lemma cast8 {x : ℤ} {r : ℤ} (h : x % 8 = r) : (x : ZMod 8) = (r : ZMod 8) := by
  have e : x = x % 8 + x / 8 * 8 := (Int.emod_add_ediv_mul x 8).symm
  rw [e, h]; push_cast; rw [show (8 : ZMod 8) = 0 from rfl]; ring

theorem half_cube_integral (x y d : ℤ) (hx : x % 2 = 1) (hy : y % 2 = 1) (hd : d % 8 = 5) :
    (8 : ℤ) ∣ x ^ 3 + 3 * x * y ^ 2 * d ∧ (8 : ℤ) ∣ 3 * x ^ 2 * y + y ^ 3 * d := by
  have key : ∀ a b : ZMod 8, (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) → (b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7) →
      a ^ 3 + 3 * a * b ^ 2 * 5 = 0 ∧ 3 * a ^ 2 * b + b ^ 3 * 5 = 0 := by decide
  have ha : (x : ZMod 8) = 1 ∨ (x : ZMod 8) = 3 ∨ (x : ZMod 8) = 5 ∨ (x : ZMod 8) = 7 := by
    rcases odd_mod8 hx with h | h | h | h <;> simp [cast8 h]
  have hb : (y : ZMod 8) = 1 ∨ (y : ZMod 8) = 3 ∨ (y : ZMod 8) = 5 ∨ (y : ZMod 8) = 7 := by
    rcases odd_mod8 hy with h | h | h | h <;> simp [cast8 h]
  have hc : (d : ZMod 8) = 5 := by simp [cast8 hd]
  obtain ⟨k1, k2⟩ := key _ _ ha hb
  have conv : ∀ z : ℤ, (z : ZMod 8) = 0 → (8 : ℤ) ∣ z := fun z h => by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd z 8).mp h
  exact ⟨conv _ (by push_cast; rw [hc]; exact k1), conv _ (by push_cast; rw [hc]; exact k2)⟩

theorem half_sq_not_integral (x y d : ℤ) (hx : x % 2 = 1) (hy : y % 2 = 1) (hd : d % 8 = 5) :
    ¬ (4 : ℤ) ∣ x ^ 2 + y ^ 2 * d := by
  have h4 : d % 4 = 1 := by omega
  rw [Int.dvd_iff_emod_eq_zero, Int.add_emod, Int.mul_emod, pow_two, pow_two, Int.mul_emod x, Int.mul_emod y, h4]
  have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  have hy4 : y % 4 = 1 ∨ y % 4 = 3 := by omega
  rcases hx4 with h | h <;> rcases hy4 with k | k <;> simp [h, k]

end MovingFrames

#print axioms MovingFrames.half_cube_integral
#print axioms MovingFrames.half_sq_not_integral
