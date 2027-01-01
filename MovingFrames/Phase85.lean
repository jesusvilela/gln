import MovingFrames.Phase84

/-! Phase 85. The exceptional primes are exactly the Lucas–Wieferich primes (p ∤ b). -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

variable {g : GaussianInt} {K : GaussianInt}

/-- A collision at depth n gives an exact congruence at depth 4n. -/
theorem coll_four {n : ℕ} (h : Coll g K n) : K ∣ g ^ (4 * n) - star g ^ (4 * n) := by
  obtain ⟨u, hu⟩ := h
  have e : g ^ (4 * n) - star g ^ (4 * n) =
      (g ^ n * u - star g ^ n) * ((g ^ n * u) ^ 3 + (g ^ n * u) ^ 2 * star g ^ n +
        g ^ n * u * (star g ^ n) ^ 2 + (star g ^ n) ^ 3) := by
    have h4 := unit_pow_four u
    rw [mul_comm 4 n, pow_mul, pow_mul]
    linear_combination (-(g ^ n) ^ 4) * h4
  rw [e]; exact dvd_mul_of_dvd_left hu _

variable {p : ℕ} [hp : Fact p.Prime]

/-- P146. -/
theorem lucas_wieferich_iff {ℓ : ℕ} [hl : Fact ℓ.Prime] (hpl : p ≠ ℓ) (hp2 : p ≠ 2)
    (hg : g * star g = (ℓ : GaussianInt)) (hb : ¬ (p : ℤ) ∣ g.im)
    {B : ℕ} (hB : Coll g ((p : ℤ) : GaussianInt) B) :
    (p : ℤ) ^ 2 ∣ lucasU (2 * g.re) (g.re ^ 2 + g.im ^ 2) (4 * B) ↔
      Coll g ((((p : ℤ) ^ 2 : ℤ)) : GaussianInt) B := by
  constructor
  · intro h
    have h4 := lucas_coll g hp2 hb _ h
    -- lift: C(p, B) ⇒ C(p², B p)
    have lift : Coll g ((((p : ℤ) ^ 2 : ℤ)) : GaussianInt) (B * p) := by
      obtain ⟨u, hu⟩ := hB
      refine ⟨u ^ p, ?_⟩
      have := lift_step (p := p) (k := 1) le_rfl (x := g ^ B * u) (y := star g ^ B)
        (by rw [pow_one]; push_cast at hu ⊢; exact hu)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← Units.val_pow_eq_pow_val] at this
      push_cast; exact this
    have hgcd := coll_gcd (fun k x h => canc_pow (g := g) hpl hg 2 k x h) _ _ h4 lift
    have e : Nat.gcd (4 * B) (B * p) = B := by
      have cp : Nat.Coprime 4 p := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl]
        exact Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm hp2))
      rw [mul_comm 4 B, Nat.gcd_mul_left, cp.gcd_eq_one, mul_one]
    rwa [e] at hgcd
  · intro h
    have := coll_four h
    exact (lucas_dvd_iff g hp2 hb 2 _).mp (by push_cast at this ⊢; exact this)

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms coll_four
#print axioms lucas_wieferich_iff
