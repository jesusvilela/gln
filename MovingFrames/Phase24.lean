import MovingFrames.Phase23

/-! Phase 24. Ray-twisted comparisons recover chain counts at the place
2+i, with the finite label group of one modulus M. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre
  MovingFrames.FiniteTests
variable {M : ℤ}

/-- The separation premise of `finite_factor`, for ideal ray labels. -/
theorem ray_sep (h5 : IsCoprime M 5) {B : ℕ} (big : 4 * 5 ^ B < M * M) :
    ∀ k ≤ B, ∀ I : Ideal GaussianInt, I.absNorm = 5 ^ k → I ≠ fibre.P 0 ^ k →
      idealLabel M (fibre.P 0 ^ k) ≠ idealLabel M I := by
  intro k hk I hn ne
  obtain ⟨a, hsum, rfl⟩ := fibre.monomials split k I hn
  have ne' : a ≠ Pi.single 0 k := fun e => ne (by rw [e, monoIdeal_single])
  rw [← monoIdeal_single, idealLabel_mono h5, idealLabel_mono h5, mono_single]
  exact (ray_separated h5 big k hk a hsum ne').symm

/-- Equal ray-twisted tails at one probe depth identify the local inverse
polynomial at 2+i, when its degree is at most B. -/
theorem ray_factor (h5 : IsCoprime M 5) {B : ℕ} (big : 4 * 5 ^ B < M * M)
    {d e : ℕ → ℕ} (L₁ : fibre.LocalData 0 d) (L₂ : fibre.LocalData 0 e) (m : ℕ)
    (hd : d m ≤ B) (he : e m ≤ B)
    (h : ∀ f ∈ tests (idealLabel M),
      SameTail (twist (L₁.weight m) f) (twist (L₂.weight m) f)) :
    L₁.poly m = L₂.poly m := by
  have := finite_ray M (nonzero_modulus big)
  exact fibre.finite_factor (split 0) L₁ L₂ m B hd he (G := fun _ => Ray M)
    (fun _ => idealLabel M) (ray_sep h5 big) (fun _ _ => h)

/-- Equal ray-twisted tails at depths m, m+1 and m+2 give the number of
chains of length m+1 at the place 2+i. -/
theorem ray_count (h5 : IsCoprime M 5) {B : ℕ} (big : 4 * 5 ^ B < M * M)
    (s t : List ℕ) (L₁ : fibre.LocalData 0 (profile s)) (L₂ : fibre.LocalData 0 (profile t))
    (m : ℕ) (bound : ∀ j, m ≤ j → j ≤ m+2 → profile s j ≤ B ∧ profile t j ≤ B)
    (h : ∀ j, m ≤ j → j ≤ m+2 → ∀ f ∈ tests (idealLabel M),
      SameTail (twist (L₁.weight j) f) (twist (L₂.weight j) f)) :
    s.count (m+1) = t.count (m+1) := by
  have eq (j : ℕ) (a : m ≤ j) (b : j ≤ m+2) : profile s j = profile t j := by
    obtain ⟨hs, ht⟩ := bound j a b
    rw [← L₁.degree, ← L₂.degree, ray_factor h5 big L₁ L₂ j hs ht (h j a b)]
  rw [← recover s m, ← recover t m, eq m (by omega) (by omega),
    eq (m+1) (by omega) (by omega), eq (m+2) (by omega) (by omega)]

/-- The smallest admissible modulus for depth 2. -/
theorem eleven : IsCoprime (11 : ℤ) 5 ∧ 4 * 5 ^ 2 < (11 : ℤ) * 11 :=
  ⟨⟨1, -2, by norm_num⟩, by norm_num⟩

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms fibre
#print axioms norm_place
#print axioms idealLabel_span
#print axioms idealLabel_mono
#print axioms ray_sep
#print axioms ray_factor
#print axioms ray_count
#print axioms eleven
