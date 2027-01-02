import MovingFrames.Phase94

/-! Phase 95. The split quartic reduction: at p ≡ 1 mod 16, with p = π π̄, g and ḡ collide mod p at
depth (p−1)/16 iff g^((p−1)/4) ≡ ḡ^((p−1)/4) mod π. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

variable {p : ℕ} [hp : Fact p.Prime]

/-- P160. -/
theorem quartic_split (hp16 : p % 16 = 1) {a b : ℕ} (hab : a ^ 2 + b ^ 2 = p)
    (hπ : Prime (⟨a, b⟩ : GaussianInt))
    (pp : ((p : ℤ) : GaussianInt) = ⟨a, b⟩ * star ⟨a, b⟩)
    (hπ' : Prime (star (⟨a, b⟩ : GaussianInt))) (nπ : (⟨a, b⟩ : GaussianInt).norm = p)
    (g : GaussianInt) :
    Coll g ((p : ℤ) : GaussianInt) ((p - 1) / 16) ↔
      Ideal.Quotient.mk (Ideal.span {(⟨a, b⟩ : GaussianInt)}) g ^ ((p - 1) / 4) =
        Ideal.Quotient.mk (Ideal.span {(⟨a, b⟩ : GaussianInt)}) (star g) ^ ((p - 1) / 4) := by
  have hp1 : p % 4 = 1 := by omega
  set π : GaussianInt := ⟨a, b⟩ with hπdef
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  set q := Ideal.Quotient.mk (Ideal.span {π})
  have I2 : q ⟨0, 1⟩ ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  have e4 : (p - 1) / 4 = 4 * ((p - 1) / 16) := by omega
  have step : Coll g ((p : ℤ) : GaussianInt) ((p - 1) / 16) ↔
      ∃ u : GaussianIntˣ, q (g ^ ((p - 1) / 16) * u) = q (star g ^ ((p - 1) / 16)) := by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact (pp ▸ dvd_mul_right π (star π)).trans hu
    · rintro ⟨u, hu⟩
      refine ⟨u, lift_pi_gen hp1 hab pp hπ' nπ u _ (conj_rel g _ u) ?_⟩
      rw [← Ideal.mem_span_singleton]
      exact Ideal.Quotient.eq.mp hu
  rw [step, coll_iff_pow_four q I2 g, e4, eq_comm]

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms quartic_split
