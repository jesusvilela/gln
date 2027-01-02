import MovingFrames.Phase69

/-! Phase 70. The exact test behind the search of Phase 69: at a prime p ≠ 5, if r(p) divides some
0 < B < p, then r(p²) = r(p) iff the collision holds mod p² at depth B. Since r(p²) is r(p) or
p r(p), and p r(p) cannot divide B. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

variable {p : ℕ} [hp : Fact p.Prime]

/-- The arithmetic: r1 ∣ r2 ∣ p r1 with p prime and r1 ∣ B < p leaves r2 = r1 iff r2 ∣ B. -/
theorem key_arith {r1 r2 B q : ℕ} (hq : q.Prime) (lo : r1 ∣ r2) (hi : r2 ∣ q * r1) (r1pos : 0 < r1)
    (hr : r1 ∣ B) (hB0 : 0 < B) (hBq : B < q) : r2 = r1 ↔ r2 ∣ B := by
  constructor
  · intro e; rw [e]; exact hr
  · intro h2
    obtain ⟨d, hd⟩ := lo
    have hdq : d ∣ q := by
      rw [hd, mul_comm] at hi
      exact (Nat.mul_dvd_mul_iff_right r1pos).mp hi
    rcases (Nat.dvd_prime hq).mp hdq with rfl | rfl
    · rw [hd, mul_one]
    · exfalso
      rw [hd] at h2
      have := Nat.le_of_dvd hB0 h2
      nlinarith

/-- P120. -/
theorem exceptional_iff (h5 : p ≠ 5) {B : ℕ} (hB0 : 0 < B) (hBp : B < p)
    (hr : orderOf (label (coprime_five (p := p) h5) 0 / label (coprime_five h5) 1) ∣ B) :
    orderOf (label ((coprime_five (p := p) h5).pow_left (m := 1 + 1)) 0 /
        label ((coprime_five (p := p) h5).pow_left (m := 1 + 1)) 1) =
      orderOf (label (coprime_five (p := p) h5) 0 / label (coprime_five h5) 1) ↔
    idealLabel ((p : ℤ) ^ (1 + 1)) (fibre.P 0 ^ B) = idealLabel ((p : ℤ) ^ (1 + 1)) (fibre.P 1 ^ B) := by
  obtain ⟨lo, hi⟩ := order_prime_pow (p := p) h5 1
  rw [pow_one] at hi
  rw [collide_order ((coprime_five (p := p) h5).pow_left (m := 1 + 1))]
  exact key_arith hp.out lo hi (order_pos _ (by exact_mod_cast hp.out.ne_zero)) hr hB0 hBp

/-- P121, p ≡ 3 mod 4. -/
theorem exceptional_iff_three (hp3 : p % 4 = 3) :
    orderOf (label ((coprime_five (p := p) (by omega)).pow_left (m := 1 + 1)) 0 /
        label ((coprime_five (p := p) (by omega)).pow_left (m := 1 + 1)) 1) =
      orderOf (label (coprime_five (p := p) (by omega)) 0 / label (coprime_five (by omega)) 1) ↔
    let a := (v0 ^ ((p + 1) / 4)).re
    let b := (v0 ^ ((p + 1) / 4)).im
    (p : ℤ) ^ (1 + 1) ∣ 2 * a ∨ (p : ℤ) ^ (1 + 1) ∣ 2 * b ∨ (p : ℤ) ^ (1 + 1) ∣ a + b ∨
      (p : ℤ) ^ (1 + 1) ∣ a - b := by
  have p2 := hp.out.two_le
  rw [exceptional_iff (by omega) (by omega) (by omega) (order_dvd_prime hp3),
    collide_iff ((coprime_five (p := p) (by omega)).pow_left (m := 1 + 1))]

/-- P121, p ≡ 1 mod 4, p ≠ 5. -/
theorem exceptional_iff_one (hp1 : p % 4 = 1) (h5 : p ≠ 5) :
    orderOf (label ((coprime_five (p := p) h5).pow_left (m := 1 + 1)) 0 /
        label ((coprime_five (p := p) h5).pow_left (m := 1 + 1)) 1) =
      orderOf (label (coprime_five (p := p) h5) 0 / label (coprime_five h5) 1) ↔
    let a := (v0 ^ ((p - 1) / 4)).re
    let b := (v0 ^ ((p - 1) / 4)).im
    (p : ℤ) ^ (1 + 1) ∣ 2 * a ∨ (p : ℤ) ^ (1 + 1) ∣ 2 * b ∨ (p : ℤ) ^ (1 + 1) ∣ a + b ∨
      (p : ℤ) ^ (1 + 1) ∣ a - b := by
  have p2 := hp.out.two_le
  rw [exceptional_iff h5 (by omega) (by omega) (order_dvd_prime_one hp1 h5),
    collide_iff ((coprime_five (p := p) h5).pow_left (m := 1 + 1))]

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms exceptional_iff
#print axioms exceptional_iff_three
#print axioms exceptional_iff_one
