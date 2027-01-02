import MovingFrames.Phase81

/-! Phase 84. The Lucas sequence U(2a, a² + b²) and the collisions of g = a + b i. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre

/-- The Lucas sequence U(P, Q). -/
def lucasU (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

/-- P144, first part: (g − ḡ) U_n = g^n − ḡ^n. -/
theorem lucas_identity (g : GaussianInt) (n : ℕ) :
    (g - star g) * ((lucasU (2 * g.re) (g.re ^ 2 + g.im ^ 2) n : ℤ) : GaussianInt) =
      g ^ n - star g ^ n := by
  have hs : g + star g = ((2 * g.re : ℤ) : GaussianInt) := by
    ext <;> simp [Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
  have hp : g * star g = ((g.re ^ 2 + g.im ^ 2 : ℤ) : GaussianInt) := by
    ext <;> simp [Zsqrtd.im_intCast, sq]; ring
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [lucasU]
    | 1, _ => simp [lucasU]
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      rw [show ((lucasU (2 * g.re) (g.re ^ 2 + g.im ^ 2) (n + 2) : ℤ) : GaussianInt) =
          ((2 * g.re : ℤ) : GaussianInt) * ((lucasU (2 * g.re) (g.re ^ 2 + g.im ^ 2) (n + 1) : ℤ) : GaussianInt) -
          ((g.re ^ 2 + g.im ^ 2 : ℤ) : GaussianInt) * ((lucasU (2 * g.re) (g.re ^ 2 + g.im ^ 2) n : ℤ) : GaussianInt) by
        rw [lucasU]; push_cast; ring, ← hs, ← hp]
      linear_combination (g + star g) * h1 - g * star g * h0

variable {p : ℕ} [hp : Fact p.Prime]

/-- P144, second part: for an odd prime p ∤ b, p^k ∣ U_n iff p^k ∣ g^n − ḡ^n. -/
theorem lucas_dvd_iff (g : GaussianInt) (hp2 : p ≠ 2) (hb : ¬ (p : ℤ) ∣ g.im) (k n : ℕ) :
    (((p : ℤ) ^ k : ℤ) : GaussianInt) ∣ g ^ n - star g ^ n ↔
      (p : ℤ) ^ k ∣ lucasU (2 * g.re) (g.re ^ 2 + g.im ^ 2) n := by
  rw [← lucas_identity]
  have e : g - star g = ((2 * g.im : ℤ) : GaussianInt) * ⟨0, 1⟩ := by
    ext <;> simp [Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.out.two_le
    omega
  have cop : IsCoprime ((p : ℤ) ^ k) (2 * g.im) :=
    IsCoprime.pow_left (IsCoprime.mul_right ((Irreducible.coprime_iff_not_dvd hpz.irreducible).mpr h2)
      ((Irreducible.coprime_iff_not_dvd hpz.irreducible).mpr hb))
  have hunit : IsUnit (⟨0, 1⟩ : GaussianInt) := (Units.mkOfMulEqOne _ (-⟨0, 1⟩) (by decide)).isUnit
  constructor
  · intro h
    rw [e, mul_assoc] at h
    have h' := dvd_of_coprime_mul cop h
    rw [hunit.dvd_mul_left] at h'
    exact (Zsqrtd.intCast_dvd_intCast _ _).mp h'
  · intro h
    exact dvd_mul_of_dvd_right ((Zsqrtd.intCast_dvd_intCast _ _).mpr h) _

/-- P145: a Lucas divisibility p² ∣ U_n gives a collision mod p² at depth n. -/
theorem lucas_coll (g : GaussianInt) (hp2 : p ≠ 2) (hb : ¬ (p : ℤ) ∣ g.im) (n : ℕ)
    (h : (p : ℤ) ^ 2 ∣ lucasU (2 * g.re) (g.re ^ 2 + g.im ^ 2) n) :
    Coll g ((((p : ℤ) ^ 2 : ℤ)) : GaussianInt) n :=
  ⟨1, by rw [Units.val_one, mul_one]; exact (lucas_dvd_iff g hp2 hb 2 n).mpr h⟩

/-- Sanity check: 463² ∣ U₄₆₄(4, 5). -/
theorem lucas_463 : (463 : ℤ) ^ 2 ∣ lucasU 4 5 464 := by
  decide +kernel

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms lucas_identity
#print axioms lucas_dvd_iff
#print axioms lucas_coll
#print axioms lucas_463
