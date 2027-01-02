import MovingFrames.Phase116

/-! # Phase 117 · The unit-order table, modulo the quartic bit

For z with z^(4B) = 1, the value of gcd(orderOf z, 4), which is the order of the
unit at the first collision (§106), is fixed by whether z is a square
(z^(2B) = 1) and a fourth power (z^B = 1), together with the parity of B:

| z            | B odd | B even |
|--------------|-------|--------|
| non-square   | 4     | 4      |  (§116)
| square only  | 2     | 4      |  (ii), (i)
| fourth power | 1     | free   |  (iii)
-/

namespace MovingFrames.Gauss

private theorem gcd_four_of_mod {ρ : ℕ} (r : ℕ) (h : ρ % 4 = r) : Nat.gcd ρ 4 = Nat.gcd r 4 := by
  rw [Nat.gcd_comm, Nat.gcd_rec, h]

/-- P191 (i): square but not a fourth power, B odd: the unit has order 2. -/
theorem gcd_two_of_square {M : Type*} [Monoid M] (z : M) {B : ℕ} (hB : B % 2 = 1)
    (h2 : z ^ (2 * B) = 1) (h1 : z ^ B ≠ 1) : Nat.gcd (orderOf z) 4 = 2 := by
  have d2 : orderOf z ∣ 2 * B := orderOf_dvd_of_pow_eq_one h2
  have nd : ¬ orderOf z ∣ B := fun h => h1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have ev : orderOf z % 2 = 0 := by
    by_contra ho
    have cop : Nat.Coprime (orderOf z) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => ho (Nat.mod_eq_zero_of_dvd h))).symm
    exact nd (cop.dvd_of_dvd_mul_left d2)
  have n4 : orderOf z % 4 ≠ 0 := by
    intro h0
    have : 4 ∣ 2 * B := (Nat.dvd_of_mod_eq_zero h0).trans d2
    omega
  rw [gcd_four_of_mod 2 (by omega)]; rfl

/-- P191 (ii): square but not a fourth power, B even: the unit has order 4. -/
theorem gcd_four_of_square_even {M : Type*} [Monoid M] (z : M) {B : ℕ} (hB : B % 2 = 0)
    (h2 : z ^ (2 * B) = 1) (h1 : z ^ B ≠ 1) : Nat.gcd (orderOf z) 4 = 4 := by
  obtain ⟨c, rfl⟩ : ∃ c, B = 2 * c := ⟨B / 2, by omega⟩
  refine gcd_four_of_nonsquare z (n := 4 * c) ⟨c, rfl⟩ ?_ ?_
  · rwa [show 4 * c = 2 * (2 * c) by ring]
  · rwa [show 4 * c / 2 = 2 * c by omega]

/-- P191 (iii): fourth power, B odd: the unit is trivial. -/
theorem gcd_one_of_fourth {M : Type*} [Monoid M] (z : M) {B : ℕ} (hB : B % 2 = 1)
    (h1 : z ^ B = 1) : Nat.gcd (orderOf z) 4 = 1 := by
  have d : orderOf z ∣ B := orderOf_dvd_of_pow_eq_one h1
  have od : orderOf z % 2 = 1 := by
    by_contra h0
    have : 2 ∣ B := (Nat.dvd_of_mod_eq_zero (by omega : orderOf z % 2 = 0)).trans d
    omega
  rcases (by omega : orderOf z % 4 = 1 ∨ orderOf z % 4 = 3) with h | h
  · rw [gcd_four_of_mod 1 h]; rfl
  · rw [gcd_four_of_mod 3 h]; rfl

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms gcd_two_of_square
#print axioms gcd_four_of_square_even
#print axioms gcd_one_of_fourth
