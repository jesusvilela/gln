import MovingFrames.Phase56

/-! Phase 63. The depth bound of Phases 21 and 24 is sharp for infinitely many moduli.
For (2+i)^j = a + b i, the modulus M = 2a or 2b, whichever is larger in absolute value, makes
(2+i)^j and (2−i)^j collide at depth j, while the bound already separates every depth below j. -/

namespace MovingFrames.Gauss
open MovingFrames.Split MovingFrames.Split.Fibre
variable {M : ℤ}

/-- Congruent elements have the same ray label. -/
theorem ray_of_mk {x y : GaussianInt} (hx : IsUnit (mk M x)) (hy : IsUnit (mk M y))
    (e : mk M x = mk M y) : ray x hx = ray y hy := by
  unfold ray
  congr 1
  exact Units.ext (by rw [IsUnit.unit_spec, IsUnit.unit_spec, e])

theorem mk_eq_of {x y c : GaussianInt} (e : x - y = (M : GaussianInt) * c) : mk M x = mk M y :=
  Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨c, e⟩)

theorem norm_v0_pow (j : ℕ) : (v0 ^ j).re * (v0 ^ j).re + (v0 ^ j).im * (v0 ^ j).im = 5 ^ j := by
  have h : (v0 ^ j).norm = 5 ^ j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ, Zsqrtd.norm_mul, ih, show v0.norm = 5 by decide, pow_succ]
  rw [Zsqrtd.norm_def] at h
  linarith

/-- For j ≥ 1, Im (2+i)^j ≡ 3 Re (2+i)^j mod 5, and 5 divides neither part. -/
theorem v0_pow_mod (j : ℕ) : 5 ∣ (v0 ^ (j + 1)).im - 3 * (v0 ^ (j + 1)).re ∧
    ¬ 5 ∣ (v0 ^ (j + 1)).re := by
  induction j with
  | zero => decide
  | succ j ih =>
    have re : (v0 ^ (j + 2)).re = 2 * (v0 ^ (j + 1)).re - (v0 ^ (j + 1)).im := by
      rw [pow_succ]; simp [v0, Zsqrtd.re_mul]; ring
    have im : (v0 ^ (j + 2)).im = (v0 ^ (j + 1)).re + 2 * (v0 ^ (j + 1)).im := by
      rw [pow_succ]; simp [v0, Zsqrtd.im_mul]; ring
    rw [re, im]
    omega

theorem w0_pow (j : ℕ) : w0 ^ j = star (v0 ^ j) := by
  rw [star_pow]; rfl

theorem coprime_two_mul {a : ℤ} (h : ¬ 5 ∣ a) : IsCoprime (2 * a) 5 := by
  apply IsCoprime.symm
  have p : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 Nat.prime_five
  rw [p.coprime_iff_not_dvd]
  omega

/-- P106: for every j ≥ 1 there is a modulus prime to 5 for which the bound of Phase 21 allows
depth j − 1 but not j, and (2+i)^j collides with (2−i)^j at depth j. -/
theorem bound_sharp (k : ℕ) : ∃ M : ℤ, IsCoprime M 5 ∧ 4 * 5 ^ k < M * M ∧
    ¬ 4 * 5 ^ (k + 1) < M * M ∧ fibre.P 1 ^ (k + 1) ≠ fibre.P 0 ^ (k + 1) ∧
      (fibre.P 1 ^ (k + 1)).absNorm = 5 ^ (k + 1) ∧
        idealLabel M (fibre.P 0 ^ (k + 1)) = idealLabel M (fibre.P 1 ^ (k + 1)) := by
  obtain ⟨hm, hre⟩ := v0_pow_mod k
  have hn := norm_v0_pow (k + 1)
  obtain ⟨z, hz⟩ : ∃ z, z = v0 ^ (k + 1) := ⟨_, rfl⟩
  rw [← hz] at hm hre hn
  have hw : w0 ^ (k + 1) = star z := by rw [w0_pow, hz]
  have P0 : fibre.P 0 ^ (k + 1) = Ideal.span {z} := by
    rw [hz, ← Ideal.span_singleton_pow]; rfl
  have P1 : fibre.P 1 ^ (k + 1) = Ideal.span {star z} := by
    rw [← hw, ← Ideal.span_singleton_pow]; rfl
  have him : ¬ 5 ∣ z.im := by omega
  have five : (0 : ℤ) < 5 ^ k := by positivity
  have p5 : (5 : ℤ) ^ (k + 1) = 5 * 5 ^ k := by ring
  -- the common part: labels from a congruence between z and star z
  have common : ∀ M : ℤ, IsCoprime M 5 → (mk M (star z) = mk M z ∨
      mk M (star z) = mk M (z * ((-1 : GaussianIntˣ) : GaussianInt))) →
      idealLabel M (fibre.P 0 ^ (k + 1)) = idealLabel M (fibre.P 1 ^ (k + 1)) := by
    intro M h5 e
    have uz : IsUnit (mk M z) := by
      rw [hz, map_pow]; exact (unit_mod h5 v0 w0 product).pow _
    have us : IsUnit (mk M (star z)) := by
      rw [← hw, map_pow]; exact (unit_mod (M := M) h5 w0 v0 (by rw [mul_comm]; exact product)).pow _
    rw [P0, P1, idealLabel_span _ uz, idealLabel_span _ us]
    rcases e with e | e
    · exact ray_of_mk uz us e.symm
    · have uzu : IsUnit (mk M (z * ((-1 : GaussianIntˣ) : GaussianInt))) := e ▸ us
      rw [ray_of_mk us uzu e, ray_unit z (-1) uz uzu]
  have ne := powers_ne (Nat.succ_ne_zero k)
  have norm1 : (fibre.P 1 ^ (k + 1)).absNorm = 5 ^ (k + 1) := by rw [map_pow, split 1]
  by_cases hab : z.im * z.im ≤ z.re * z.re
  · -- M = 2 Re z: z + star z = M, so star z ≡ −z
    have h5 := coprime_two_mul hre
    refine ⟨2 * z.re, h5, by nlinarith, by nlinarith, fun e => ne e.symm, norm1,
      common _ h5 (Or.inr (mk_eq_of (c := 1) ?_))⟩
    ext <;> first | (simp [Zsqrtd.re_intCast, Zsqrtd.im_intCast]; done) |
      (simp [Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring)
  · -- M = 2 Im z: z − star z = M i, so star z ≡ z
    have h5 := coprime_two_mul him
    refine ⟨2 * z.im, h5, by nlinarith, by nlinarith, fun e => ne e.symm, norm1,
      common _ h5 (Or.inl (mk_eq_of (c := ⟨0, -1⟩) ?_))⟩
    ext <;> first | (simp [Zsqrtd.re_intCast, Zsqrtd.im_intCast]; done) |
      (simp [Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring)

/-- For these moduli the collision depth is exactly j: the labels separate every depth below j
(Phase 24), and fail at depth j. -/
theorem depth_exact (k : ℕ) : ∃ M : ℤ, IsCoprime M 5 ∧ ¬ 4 * 5 ^ (k + 1) < M * M ∧
    (∀ j ≤ k, ∀ I : Ideal GaussianInt, I.absNorm = 5 ^ j → I ≠ fibre.P 0 ^ j →
      idealLabel M (fibre.P 0 ^ j) ≠ idealLabel M I) ∧
    ∃ I : Ideal GaussianInt, I.absNorm = 5 ^ (k + 1) ∧ I ≠ fibre.P 0 ^ (k + 1) ∧
      idealLabel M (fibre.P 0 ^ (k + 1)) = idealLabel M I := by
  obtain ⟨M, h5, big, top, ne, norm, e⟩ := bound_sharp k
  exact ⟨M, h5, top, ray_sep h5 big, _, norm, ne, e⟩

/-- P107: the bound is attained for moduli of every size. -/
theorem sharp_unbounded (N : ℕ) : ∃ M : ℤ, (N : ℤ) < |M| ∧ IsCoprime M 5 ∧
    ∃ B : ℕ, 4 * 5 ^ B < M * M ∧ ¬ 4 * 5 ^ (B + 1) < M * M ∧
      ∃ I : Ideal GaussianInt, I.absNorm = 5 ^ (B + 1) ∧ I ≠ fibre.P 0 ^ (B + 1) ∧
        idealLabel M (fibre.P 0 ^ (B + 1)) = idealLabel M I := by
  obtain ⟨M, h5, big, top, ne, norm, e⟩ := bound_sharp (2 * N)
  refine ⟨M, ?_, h5, 2 * N, big, top, _, norm, ne, e⟩
  have h1 : (N : ℤ) < 5 ^ N := by exact_mod_cast Nat.lt_pow_self (by norm_num)
  have h2 : (N : ℤ) * N < M * M := by
    have : (0 : ℤ) ≤ N := by positivity
    have sq : (5 : ℤ) ^ (2 * N) = 5 ^ N * 5 ^ N := by rw [two_mul, pow_add]
    rw [sq] at big
    nlinarith
  have h3 : M * M = |M| * |M| := (abs_mul_abs_self M).symm
  nlinarith [abs_nonneg M]

end MovingFrames.Gauss

open MovingFrames.Gauss
#print axioms bound_sharp
#print axioms depth_exact
#print axioms sharp_unbounded
