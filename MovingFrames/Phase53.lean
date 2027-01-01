import MovingFrames.Phase24

/-! Phase 53. Ray characters of ℤ[i] extended by zero: completely multiplicative on all ideals,
and sufficient for the recovery of Phase 24. -/

namespace MovingFrames.Gauss
open MovingFrames.ZeroSum MovingFrames.Split MovingFrames.Split.Fibre
  MovingFrames.FiniteTests
variable {M : ℤ}

/-- Invertibility of a generator modulo M is coprimality of the ideal to (M) (P88). -/
theorem isUnit_generator_iff (I : Ideal GaussianInt) :
    IsUnit (mk M (Submodule.IsPrincipal.generator I)) ↔
      IsCoprime I (Ideal.span {(M : GaussianInt)}) := by
  conv_rhs => rw [← Ideal.span_singleton_generator I]
  rw [Ideal.isCoprime_span_singleton_iff]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have : mk M (Submodule.IsPrincipal.generator I * y - 1) = 0 := by
      rw [map_sub, map_mul, map_one, sub_eq_zero]; exact hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)
    exact ⟨y, -z, by linear_combination hz⟩
  · rintro ⟨y, z, e⟩
    refine IsUnit.of_mul_eq_one (mk M y) ?_
    have hM : mk M (M : GaussianInt) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have := congrArg (mk M) e
    rw [map_add, map_mul, map_mul, hM, mul_zero, add_zero, map_one] at this
    rw [mul_comm]; exact this

open Classical in
/-- A ray character extended by zero to all ideals (P87). -/
noncomputable def rayChar (χ : Ray M →* ℂˣ) : Ideal GaussianInt →* ℂ where
  toFun I := if IsCoprime I (Ideal.span {(M : GaussianInt)}) then (χ (idealLabel M I) : ℂ) else 0
  map_one' := by
    have h : IsCoprime (1 : Ideal GaussianInt) (Ideal.span {(M : GaussianInt)}) := isCoprime_one_left
    have h1 : IsUnit (mk M 1) := by rw [map_one]; exact isUnit_one
    have e : idealLabel M (1 : Ideal GaussianInt) = 1 := by
      rw [Ideal.one_eq_top, ← Ideal.span_singleton_one, idealLabel_span _ h1]
      have : h1.unit = 1 := Units.ext (by simp)
      unfold ray; rw [this]; rfl
    simp only [h, ↓reduceIte, e, map_one, Units.val_one]
  map_mul' I J := by
    by_cases hI : IsCoprime I (Ideal.span {(M : GaussianInt)})
    · by_cases hJ : IsCoprime J (Ideal.span {(M : GaussianInt)})
      · have h := hI.mul_left hJ
        have e : idealLabel M (I * J) = idealLabel M I * idealLabel M J := by
          have uI := (isUnit_generator_iff I).2 hI
          have uJ := (isUnit_generator_iff J).2 hJ
          have uIJ : IsUnit (mk M (Submodule.IsPrincipal.generator I *
              Submodule.IsPrincipal.generator J)) := by rw [map_mul]; exact uI.mul uJ
          conv_lhs => rw [← Ideal.span_singleton_generator I, ← Ideal.span_singleton_generator J,
            Ideal.span_singleton_mul_span_singleton, idealLabel_span _ uIJ, ray_mul _ _ uI uJ uIJ]
          rw [← idealLabel_span _ uI, ← idealLabel_span _ uJ, Ideal.span_singleton_generator,
            Ideal.span_singleton_generator]
        simp only [h, hI, hJ, ↓reduceIte, e, map_mul, Units.val_mul]
      · have h : ¬ IsCoprime (I * J) (Ideal.span {(M : GaussianInt)}) :=
          fun h => hJ h.of_mul_left_right
        simp only [h, hJ, ↓reduceIte, mul_zero]
    · have h : ¬ IsCoprime (I * J) (Ideal.span {(M : GaussianInt)}) :=
        fun h => hI h.of_mul_left_left
      simp only [h, hI, ↓reduceIte, zero_mul]

theorem rayChar_of_coprime (χ : Ray M →* ℂˣ) {I : Ideal GaussianInt}
    (h : IsCoprime I (Ideal.span {(M : GaussianInt)})) :
    rayChar χ I = (χ (idealLabel M I) : ℂ) := by
  classical
  unfold rayChar
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, h, ↓reduceIte]

theorem rayChar_of_not_coprime (χ : Ray M →* ℂˣ) {I : Ideal GaussianInt}
    (h : ¬ IsCoprime I (Ideal.span {(M : GaussianInt)})) : rayChar χ I = 0 := by
  classical
  unfold rayChar
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, h, ↓reduceIte]

/-- The zero ideal has value 0 as soon as M is not a unit. -/
theorem rayChar_zero (χ : Ray M →* ℂˣ) (hM : ¬ IsUnit (M : GaussianInt)) : rayChar χ 0 = 0 := by
  apply rayChar_of_not_coprime
  rw [isCoprime_zero_left, Ideal.isUnit_iff, Ideal.span_singleton_eq_top]
  exact hM

/-- Ideals of norm 5ᵏ are coprime to (M) when M is prime to 5. -/
theorem coprime_of_norm (h5 : IsCoprime M 5) {k : ℕ} {I : Ideal GaussianInt}
    (hn : I.absNorm = 5 ^ k) : IsCoprime I (Ideal.span {(M : GaussianInt)}) := by
  obtain ⟨a, -, rfl⟩ := fibre.monomials split k I hn
  have u (i : Fin 2) : IsCoprime (gen i) (M : GaussianInt) := by
    have e : gen i * gen (1 - i) = 5 := by fin_cases i <;> simp [gen, product, mul_comm]
    have := h5.map (Int.castRingHom GaussianInt)
    simp only [eq_intCast, Int.cast_ofNat] at this
    rw [← e] at this
    exact this.symm.of_mul_left_left
  rw [monoIdeal_span, Ideal.isCoprime_span_singleton_iff]
  exact (u 0).pow_left.mul_left (u 1).pow_left

/-- P89: Phase 24's local recovery, from twists by genuine ray characters. -/
theorem rayChar_factor (h5 : IsCoprime M 5) {B : ℕ} (big : 4 * 5 ^ B < M * M)
    {d e : ℕ → ℕ} (L₁ : fibre.LocalData 0 d) (L₂ : fibre.LocalData 0 e) (m : ℕ)
    (hd : d m ≤ B) (he : e m ≤ B)
    (h : ∀ χ : Ray M →* ℂˣ,
      SameTail (twist (L₁.weight m) (rayChar χ)) (twist (L₂.weight m) (rayChar χ))) :
    L₁.poly m = L₂.poly m := by
  have := finite_ray M (nonzero_modulus big)
  obtain ⟨S, hs, hl⟩ := L₁.reciprocal m
  obtain ⟨U, hu, hr⟩ := L₂.reciprocal m
  apply finite_inverse (D := B) (by rwa [L₁.degree]) (by rwa [L₂.degree]) hl hr
  intro k hk
  rw [hs, hu]
  have hP : (fibre.P 0 ^ k).absNorm = 5 ^ k := by rw [map_pow, split 0]
  apply Twists.read_one (tests (idealLabel M)) (trivial_mem _) (closed _) (fibre.P 0 ^ k)
    (Ideal.finite_setOfPred_absNorm_eq (S := GaussianInt) (5 ^ k)).toFinset (by simpa using hP)
  · intro J hJ ne
    have hJ : J.absNorm = 5 ^ k := by simpa using hJ
    exact (separates _ _ _).mpr (ray_sep h5 big k hk J hJ ne)
  · rintro _ ⟨χ, rfl⟩
    obtain ⟨a, b, c⟩ := h χ
    have := LSeries.eq_of_LSeries_eventually_eq a b c (n := 5 ^ k) (by positivity)
    unfold twist at this
    have sw : ∀ w : Ideal GaussianInt → ℂ,
        ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := GaussianInt) (5 ^ k)).toFinset,
          w I * rayChar χ I =
        ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := GaussianInt) (5 ^ k)).toFinset,
          w I * (χ (idealLabel M I) : ℂ) := fun w =>
      Finset.sum_congr rfl fun I hI => by
        rw [rayChar_of_coprime χ (coprime_of_norm h5 (k := k) (by simpa using hI))]
    rw [sw, sw] at this
    exact this

/-- P89: chain counts at 2+i from twists by genuine ray characters. -/
theorem rayChar_count (h5 : IsCoprime M 5) {B : ℕ} (big : 4 * 5 ^ B < M * M)
    (s t : List ℕ) (L₁ : fibre.LocalData 0 (profile s)) (L₂ : fibre.LocalData 0 (profile t))
    (m : ℕ) (bound : ∀ j, m ≤ j → j ≤ m+2 → profile s j ≤ B ∧ profile t j ≤ B)
    (h : ∀ j, m ≤ j → j ≤ m+2 → ∀ χ : Ray M →* ℂˣ,
      SameTail (twist (L₁.weight j) (rayChar χ)) (twist (L₂.weight j) (rayChar χ))) :
    s.count (m+1) = t.count (m+1) := by
  have eq (j : ℕ) (a : m ≤ j) (b : j ≤ m+2) : profile s j = profile t j := by
    obtain ⟨hs, ht⟩ := bound j a b
    rw [← L₁.degree, ← L₂.degree, rayChar_factor h5 big L₁ L₂ j hs ht (h j a b)]
  rw [← recover s m, ← recover t m, eq m (by omega) (by omega),
    eq (m+1) (by omega) (by omega), eq (m+2) (by omega) (by omega)]

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms isUnit_generator_iff
#print axioms rayChar
#print axioms rayChar_zero
#print axioms rayChar_factor
#print axioms rayChar_count
