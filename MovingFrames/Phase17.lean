import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Analysis.Complex.Basic

namespace MovingFrames
open PowerSeries

/-- Two reciprocal expansions through degree D determine their inverse
polynomials provided both degrees are bounded by D. -/
theorem finite_inverse {P Q : Polynomial ℂ} {S T : PowerSeries ℂ} {D : ℕ}
    (hp : P.natDegree ≤ D) (hq : Q.natDegree ≤ D)
    (hs : (P : PowerSeries ℂ) * S = 1) (ht : (Q : PowerSeries ℂ) * T = 1)
    (h : ∀ i ≤ D, coeff i S = coeff i T) : P = Q := by
  have eq : trunc (D+1) S = trunc (D+1) T := by
    ext i
    rw [coeff_trunc, coeff_trunc]
    split
    · exact h i (by omega)
    · rfl
  have step (U : PowerSeries ℂ) :
      trunc (D+1) (S * U) = trunc (D+1) (T * U) := by
    rw [← trunc_trunc_mul S U, eq, trunc_trunc_mul]
  have same := step ((P : PowerSeries ℂ) * Q)
  rw [← mul_assoc, mul_comm S, hs, one_mul, mul_comm (P : PowerSeries ℂ),
    ← mul_assoc, mul_comm T, ht, one_mul] at same
  ext i
  by_cases hi : i ≤ D
  · have e := congrArg (fun p : Polynomial ℂ => p.coeff i) same.symm
    simpa [coeff_trunc, Nat.lt_succ_of_le hi] using e
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

end MovingFrames
