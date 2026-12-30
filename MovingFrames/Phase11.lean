import MovingFrames.Phase10
import Mathlib.NumberTheory.LSeries.Injectivity

namespace MovingFrames.Split
variable {R ι : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
  [Module.Finite ℤ R] [Infinite R] {p : ℕ}

/-- Enumerate every maximal ideal above p. Only the chosen place needs norm p. -/
structure Fibre (R ι : Type*) [CommRing R] [IsDedekindDomain R] (p : ℕ) where
  prime : p.Prime
  P : ι → Ideal R
  maxi : ∀ i, (P i).IsMaximal
  inj : Function.Injective P
  above : ∀ i, (P i).under ℤ = Ideal.span {(p : ℤ)}
  full : ∀ Q : Ideal R, Q.IsMaximal → Q.under ℤ = Ideal.span {(p : ℤ)} → ∃ i, P i = Q

namespace Fibre
variable (D : Fibre R ι p)

def keep (a : R) (I : Ideal R) := ∀ w, I ≤ D.P w → a ∉ D.P w

omit [Module.Free ℤ R] [Module.Finite ℤ R] [Infinite R] in
theorem keep_mul (a : R) (I J : Ideal R) :
    D.keep a (I*J) ↔ D.keep a I ∧ D.keep a J := by
  constructor
  · intro h
    exact ⟨fun w hw => h w (Ideal.mul_le_left.trans hw),
      fun w hw => h w (Ideal.mul_le_right.trans hw)⟩
  · rintro ⟨h,k⟩ w hw
    exact ((D.maxi w).isPrime.mul_le.mp hw).elim (h w) (k w)

omit [Module.Free ℤ R] [Module.Finite ℤ R] [Infinite R] in
theorem powers {v : ι} {a : R} (ha : Selects D.P v a) (k : ℕ) :
    D.keep a (D.P v ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact fun w h => ((D.maxi w).ne_top (top_unique h)).elim
  | succ k ih =>
    rw [pow_succ, keep_mul]
    exact ⟨ih, fun w h => (ha w).mpr (D.inj ((D.maxi v).eq_of_le (D.maxi w).ne_top h)).symm⟩

theorem only_power {v : ι} {a : R} (ha : Selects D.P v a)
    (hv : (D.P v).absNorm = p) (k : ℕ) (I : Ideal R)
    (hn : I.absNorm = p^k) (ok : D.keep a I) : I = D.P v ^ k := by
  induction k generalizing I with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Ideal.absNorm_eq_one_iff.mp (by simpa using hn)
  | succ k ih =>
    obtain ⟨Q,hQ,hp,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' D.prime I
      (by rw [hn, pow_succ']; exact dvd_mul_right _ _)
    obtain ⟨w,rfl⟩ := D.full Q hQ hp
    have e := (ha w).mp (ok w (Ideal.dvd_iff_le.mp hdiv))
    subst w
    obtain ⟨J,rfl⟩ := hdiv
    rw [map_mul, hv, pow_succ'] at hn
    rw [pow_succ', ih J (Nat.eq_of_mul_eq_mul_left D.prime.pos hn) ((D.keep_mul ..).mp ok).2]

noncomputable def sieve (a : R) (b : Ideal R → ℂ) (n : ℕ) : ℂ := by
  classical
  exact ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := R) n).toFinset,
    if D.keep a I then b I else 0

theorem isolate {v : ι} {a : R} (ha : Selects D.P v a)
    (hv : (D.P v).absNorm = p) (b : Ideal R → ℂ) (k : ℕ) :
    D.sieve a b (p^k) = b (D.P v ^ k) := by
  classical
  unfold sieve
  rw [Finset.sum_eq_single (D.P v ^ k), ite_eq_left (D.powers ha k)]
  · intro I h ne
    exact ite_eq_right (fun ok => ne (D.only_power ha hv k I (by simpa using h) ok))
  · intro h
    exact (h (by simp [map_pow, hv])).elim

end Fibre
end MovingFrames.Split
