import MovingFrames.Phase47
import MovingFrames.Phase50
import Mathlib.Dynamics.Newton
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Phase 51. Over an algebraically closed field with 2 ≠ 0, skew nilpotents are O-conjugate
iff their kernel profiles agree, and every very even nilpotent splits under SO. -/

namespace MovingFrames.Isometry
open Polynomial Module

variable {K : Type*} [Field K]

/-! ### Square roots that are polynomials (P80) -/

theorem prod_dvd_pow (f : K[X]) (s : Multiset K) (h : ∀ c ∈ s, X - C c ∣ f) :
    (s.map fun c => X - C c).prod ∣ f ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons c s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (h c (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem sqrt_poly [IsAlgClosed K] (two : (2 : K) ≠ 0) (m : K[X]) (hm : m ≠ 0)
    (h0 : m.eval 0 ≠ 0) : ∃ p : K[X], m ∣ p ^ 2 - X := by
  classical
  choose r hr using fun c : K => IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
  let q := Lagrange.interpolate m.roots.toFinset id r
  have hq : ∀ c ∈ m.roots, X - C c ∣ q ^ 2 - X := by
    intro c hc
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X]
    have : eval (id c) q = r c :=
      Lagrange.eval_interpolate_at_node r (Set.injOn_id _) (Multiset.mem_toFinset.2 hc)
    rw [id] at this
    rw [this, hr, sub_self]
  have hnil : m ∣ (q ^ 2 - X) ^ Multiset.card m.roots := by
    have e := (IsAlgClosed.splits m).eq_prod_roots
    have := prod_dvd_pow _ _ hq
    generalize Multiset.card m.roots = k at this ⊢
    rw [e, C_mul_dvd (leadingCoeff_ne_zero.2 hm)]
    exact this
  -- Newton in K[X]/(m)
  let S := AdjoinRoot m
  let x : S := AdjoinRoot.mk m q
  let a : S := AdjoinRoot.root m
  have hxa : IsNilpotent (x ^ 2 - a) := ⟨Multiset.card m.roots, by
    have := AdjoinRoot.mk_eq_zero.2 hnil
    simpa [x, a] using this⟩
  have ha : IsUnit a := by
    have hc : IsCoprime (X : K[X]) m := by
      rw [(prime_X (R := K)).coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero]
      exact h0
    obtain ⟨u, v, huv⟩ := hc
    have := congrArg (AdjoinRoot.mk m) huv
    simp only [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_self, mul_zero, add_zero,
      map_one] at this
    exact IsUnit.of_mul_eq_one_right _ this
  have hx : IsUnit x := by
    have : IsUnit (x ^ 2) := by
      have := IsNilpotent.isUnit_add_left_of_commute hxa ha (Commute.all _ _)
      simpa using this
    exact (isUnit_pow_iff two_ne_zero).1 this
  have h2 : IsUnit (2 : S) := by
    have := (isUnit_iff_ne_zero.2 two).map (algebraMap K S)
    rwa [map_ofNat] at this
  let P : S[X] := X ^ 2 - C a
  obtain ⟨y, ⟨-, hy⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero (P := P) (x := x)
    (by simpa [P] using hxa) (by simpa [P, one_add_one_eq_two] using h2.mul hx)
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  refine ⟨p, AdjoinRoot.mk_eq_zero.1 ?_⟩
  simpa [P, a] using hy

/-! ### From GL to O (P81) -/

section Matrix
variable {n : ℕ}

theorem intertwine {G a b : Matrix (Fin n) (Fin n) K} (h : G * a = b * G) (p : K[X]) :
    G * aeval a p = aeval b p * G := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
  | monomial k c =>
    have : G * a ^ k = b ^ k * G := (show SemiconjBy G a b from h).pow_right k
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, Matrix.mul_smul,
      Matrix.smul_mul, this]

theorem aeval_transpose (a : Matrix (Fin n) (Fin n) K) (p : K[X]) :
    aeval a.transpose p = (aeval a p).transpose := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.transpose_add, hp, hq]
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      Matrix.transpose_smul, Matrix.transpose_pow]

/-- An invertible matrix over an algebraically closed field with 2 ≠ 0 has a square root
that is a polynomial in it. -/
theorem sqrt_matrix [IsAlgClosed K] (two : (2 : K) ≠ 0) (a : Matrix (Fin n) (Fin n) K)
    (ha : IsUnit a) : ∃ p : K[X], aeval a p * aeval a p = a := by
  have h0 : a.charpoly.eval 0 ≠ 0 := by
    have hd : a.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 ha).ne_zero
    intro h
    apply hd
    rw [Matrix.det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero, h, mul_zero]
  obtain ⟨p, c, hp⟩ := sqrt_poly two a.charpoly a.charpoly_monic.ne_zero h0
  refine ⟨p, ?_⟩
  have := congrArg (aeval a) hp
  rw [map_mul, Matrix.aeval_self_charpoly, zero_mul, map_sub, map_pow, aeval_X,
    sub_eq_zero] at this
  rw [← sq, this]

/-- P81: for G-skew matrices, GL-conjugacy implies conjugacy by an isometry of G. -/
theorem isometry_of_conj [IsAlgClosed K] (two : (2 : K) ≠ 0)
    {G N N' g : Matrix (Fin n) (Fin n) K} (hG : G.transpose = G) (uG : IsUnit G)
    (hN : N.transpose * G + G * N = 0) (hN' : N'.transpose * G + G * N' = 0)
    (ug : IsUnit g) (hg : g * N = N' * g) :
    ∃ X : Matrix (Fin n) (Fin n) K, X.transpose * G * X = G ∧ X * N = N' * X := by
  have dG := (Matrix.isUnit_iff_isUnit_det _).1 uG
  have dg := (Matrix.isUnit_iff_isUnit_det _).1 ug
  have sN : N.transpose * G = -(G * N) := eq_neg_of_add_eq_zero_left hN
  have sN' : N'.transpose * G = -(G * N') := eq_neg_of_add_eq_zero_left hN'
  have tg : N.transpose * g.transpose = g.transpose * N'.transpose := by
    rw [← Matrix.transpose_mul, hg, Matrix.transpose_mul]
  obtain ⟨a, adef⟩ : ∃ a, a = G⁻¹ * (g.transpose * G * g) := ⟨_, rfl⟩
  have Ga : G * a = g.transpose * G * g := by
    rw [adef]; exact Matrix.mul_nonsing_inv_cancel_left _ _ dG
  have aG : G * a = a.transpose * G := by
    have := congrArg Matrix.transpose Ga
    rw [Matrix.transpose_mul, hG] at this
    rw [this, Ga]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hG, Matrix.mul_assoc]
  have ua : IsUnit a := adef ▸ (Matrix.isUnit_nonsing_inv_iff.2 uG).mul
    ((((Matrix.isUnit_transpose g).2 ug).mul uG).mul ug)
  have Na : N * a = a * N := by
    apply uG.mul_left_cancel
    calc G * (N * a) = -(N.transpose * (G * a)) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sN, Matrix.neg_mul, neg_neg]
      _ = -(g.transpose * (N'.transpose * G) * g) := by
          rw [Ga]; simp only [← Matrix.mul_assoc]; rw [tg]
      _ = g.transpose * G * (N' * g) := by
          rw [sN']; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = G * (a * N) := by
          rw [← hg, ← Matrix.mul_assoc G a, Ga]; simp only [Matrix.mul_assoc]
  obtain ⟨p, hp⟩ := sqrt_matrix two a ua
  set h := aeval a p with hdef
  have uh : IsUnit h := (isUnit_pow_iff two_ne_zero).1 (by rw [sq, hp]; exact ua)
  have dh := (Matrix.isUnit_iff_isUnit_det _).1 uh
  have Gh : G * h = h.transpose * G := by rw [hdef, intertwine aG p, aeval_transpose]
  have Nh : N * h = h * N := intertwine Na p
  refine ⟨g * h⁻¹, ?_, ?_⟩
  · have e : h.transpose * G * h = g.transpose * G * g := by
      rw [← Gh, Matrix.mul_assoc, hp, Ga]
    rw [Matrix.transpose_mul]
    calc h⁻¹.transpose * g.transpose * G * (g * h⁻¹)
        = h⁻¹.transpose * (g.transpose * G * g) * h⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (h * h⁻¹).transpose * G * (h * h⁻¹) := by
          rw [← e, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = G := by rw [Matrix.mul_nonsing_inv _ dh]; simp
  · have : h⁻¹ * N = N * h⁻¹ := by
      apply uh.mul_left_cancel
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ dh, ← Matrix.mul_assoc, ← Nh, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ dh, Matrix.mul_one]
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]

/-- GL-conjugacy of nilpotent matrices from equal kernel profiles. -/
theorem conj_of_profile {N N' : Matrix (Fin n) (Fin n) K} {k k' : ℕ} (hN : N ^ k = 0)
    (hN' : N' ^ k' = 0) (h : ∀ m, finrank K (LinearMap.ker (N.mulVecLin ^ m)) =
      finrank K (LinearMap.ker (N'.mulVecLin ^ m))) :
    ∃ g : Matrix (Fin n) (Fin n) K, IsUnit g ∧ g * N = N' * g := by
  have z : ∀ {M : Matrix (Fin n) (Fin n) K} {j}, M ^ j = 0 → M.mulVecLin ^ j = 0 := by
    intro M j hj; rw [← Compound.mulVecLin_pow, hj, Matrix.mulVecLin_zero]
  obtain ⟨e, he⟩ := (Jordan.nilpotent_classification (z hN) (z hN')).2 h
  have l : LinearMap.toMatrix' (e : (Fin n → K) →ₗ[K] (Fin n → K)) * LinearMap.toMatrix'
      (e.symm : (Fin n → K) →ₗ[K] (Fin n → K)) = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  refine ⟨LinearMap.toMatrix' (e : (Fin n → K) →ₗ[K] (Fin n → K)), IsUnit.of_mul_eq_one _ l, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_apply',
    Matrix.toLin'_apply', ← he]
  refine LinearMap.ext fun x => ?_
  simp [LinearEquiv.conj_apply]

theorem pow_eq_zero_of_profile {N : Matrix (Fin n) (Fin n) K} {k : ℕ}
    (h : finrank K (LinearMap.ker (N.mulVecLin ^ k)) = n) : N ^ k = 0 := by
  have : LinearMap.ker (N.mulVecLin ^ k) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun])
  rw [← Compound.mulVecLin_pow, LinearMap.ker_eq_top] at this
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply', this, map_zero]

/-- Skew nilpotents are conjugate by an isometry iff their kernel profiles agree. -/
theorem isometry_classification [IsAlgClosed K] (two : (2 : K) ≠ 0)
    {G N N' : Matrix (Fin n) (Fin n) K} (hG : G.transpose = G) (uG : IsUnit G)
    (hN : N.transpose * G + G * N = 0) (hN' : N'.transpose * G + G * N' = 0) {k k' : ℕ}
    (nN : N ^ k = 0) (nN' : N' ^ k' = 0) :
    (∃ X : Matrix (Fin n) (Fin n) K, X.transpose * G * X = G ∧ X * N = N' * X) ↔
      ∀ m, finrank K (LinearMap.ker (N.mulVecLin ^ m)) =
        finrank K (LinearMap.ker (N'.mulVecLin ^ m)) := by
  constructor
  · rintro ⟨X, hX, hc⟩ m
    have uX : IsUnit X.det := by
      have h := congrArg Matrix.det hX
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
      refine isUnit_iff_ne_zero.2 fun h0 => ((Matrix.isUnit_iff_isUnit_det _).1 uG).ne_zero ?_
      rw [← h, h0, mul_zero]
    have hm : X * N ^ m = N' ^ m * X := (show SemiconjBy X N N' from hc).pow_right m
    rw [← Compound.mulVecLin_pow, ← Compound.mulVecLin_pow, Compound.kernel_dim,
      Compound.kernel_dim, ← Matrix.rank_mul_eq_right_of_isUnit_det X (N ^ m) uX, hm,
      Matrix.rank_mul_eq_left_of_isUnit_det X (N' ^ m) uX]
  · intro h
    obtain ⟨g, ug, hg⟩ := conj_of_profile nN nN' h
    exact isometry_of_conj two hG uG hN hN' ug hg

end Matrix

/-! ### Every very even partition at once (P82) -/

section VeryEven
open MovingFrames.Compound MovingFrames.Canon

/-- The very even partition made of pairs [2(t+1), 2(t+1)], t ∈ l. -/
def veryEven (l : List ℕ) : List ℕ := l.flatMap fun t => List.replicate 2 (2 * (t + 1))

/-- Every nonempty very even partition has a skew representative with L(N) = low. -/
theorem exists_witness (l : List ℕ) (hl : l ≠ []) :
    ∃ (n : ℕ) (N : Matrix (Fin (n + n)) (Fin (n + n)) K),
      N.transpose * split n + split n * N = 0 ∧
      canon (Matrix.toLin' N) = LinearMap.range (Matrix.toLin' (M₀ (R := K) (n := n))) ∧
      (∀ m, finrank K (LinearMap.ker (N.mulVecLin ^ m)) = profile (veryEven l) m) ∧
      ∃ j, ∀ m, j ≤ m → finrank K (LinearMap.ker (N.mulVecLin ^ m)) = n + n := by
  induction l with
  | nil => exact absurd rfl hl
  | cons t l ih =>
    have full : ∀ m, 2 * (t + 1) ≤ m →
        finrank K (LinearMap.ker ((Nu (K := K) t).mulVecLin ^ m)) =
          ((t + 1) + (t + 1)) + ((t + 1) + (t + 1)) := by
      intro m hm
      rw [profile_Nu, profile_replicate, Nat.min_eq_right hm]; omega
    by_cases h : l = []
    · subst h
      refine ⟨_, Nu t, lie_Nu t, canon_Nu t, fun m => ?_, _, full⟩
      rw [profile_Nu]; simp [veryEven]
    · obtain ⟨n, N, h₁, h₂, h₃, j, hj⟩ := ih h
      refine ⟨_, glue (Nu t) N, lie_glue (lie_Nu t) h₁, canon_glue _ _ (canon_Nu t) h₂,
        fun m => ?_, max (2 * (t + 1)) j, fun m hm => ?_⟩
      · rw [profile_glue _ _ _ _ (profile_Nu t) h₃, veryEven, veryEven, List.flatMap_cons]
      · rw [ker_glue_pow, full m (le_trans (le_max_left _ _) hm),
          hj m (le_trans (le_max_right _ _) hm)]
        omega

/-- P82: over an algebraically closed field with 2 ≠ 0, every nilpotent of 𝔰𝔬(2n) with very
even Jordan type fails to be SO-conjugate to its reflection PNP. -/
theorem very_even_splits [IsAlgClosed K] (two : (2 : K) ≠ 0) {n : ℕ} (i₀ : Fin n) (l : List ℕ)
    (N : Matrix (Fin (n + n)) (Fin (n + n)) K) (hN : N.transpose * split n + split n * N = 0)
    {k : ℕ} (nil : N ^ k = 0)
    (hp : ∀ m, finrank K (LinearMap.ker (N.mulVecLin ^ m)) = profile (veryEven l) m) :
    ¬ ∃ X : Matrix (Fin (n + n)) (Fin (n + n)) K, X.transpose * split n * X = split n ∧
      X.det = 1 ∧ X * N = (Pm i₀ * N * Pm i₀) * X := by
  have full : ∀ m, k ≤ m → finrank K (LinearMap.ker (N.mulVecLin ^ m)) = n + n := by
    intro m hm
    rw [← Compound.mulVecLin_pow, kernel_dim, pow_eq_zero_of_le hm nil, Matrix.rank_zero,
      Nat.sub_zero]
  have hl : l ≠ [] := by
    rintro rfl
    have := i₀.isLt
    have h := full k le_rfl
    rw [hp] at h
    simp [veryEven, profile] at h
    omega
  obtain ⟨n', N₀, h₁, h₂, h₃, j, hj⟩ := exists_witness (K := K) l hl
  obtain rfl : n' = n := by
    have a := hj (max j k) (le_max_left _ _)
    have b := full (max j k) (le_max_right _ _)
    rw [h₃] at a; rw [hp] at b; omega
  have nil₀ := pow_eq_zero_of_profile (hj j le_rfl)
  have uG : IsUnit (split (R := K) n') := IsUnit.of_mul_eq_one _ (split_sq n')
  obtain ⟨Y, hY, hc⟩ := (isometry_classification two split_transpose uG h₁ hN nil₀ nil).2
    fun m => by rw [h₃, hp]
  rintro ⟨X, hX, hd, hXN⟩
  apply not_SO_of_canon i₀ two N₀ h₂
  have uY : IsUnit Y.det := by
    have h := congrArg Matrix.det hY
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
    refine isUnit_iff_ne_zero.2 fun h0 => ((Matrix.isUnit_iff_isUnit_det _).1 uG).ne_zero ?_
    rw [← h, h0, mul_zero]
  have comp : ∀ {A B : Matrix (Fin (n' + n')) (Fin (n' + n')) K},
      A.transpose * split n' * A = split n' → B.transpose * split n' * B = split n' →
      (A * B).transpose * split n' * (A * B) = split n' := by
    intro A B hA hB
    calc (A * B).transpose * split n' * (A * B)
        = B.transpose * (A.transpose * split n' * A) * B := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = split n' := by rw [hA, hB]
  have hYi : (Y⁻¹).transpose * split n' * Y⁻¹ = split n' := by
    calc (Y⁻¹).transpose * split n' * Y⁻¹
        = (Y * Y⁻¹).transpose * split n' * (Y * Y⁻¹) := by
          rw [Matrix.transpose_mul]; nth_rw 1 [← hY]; simp only [Matrix.mul_assoc]
      _ = split n' := by rw [Matrix.mul_nonsing_inv _ uY]; simp
  have hZ : Pm i₀ * X * N = N * (Pm i₀ * X) := by
    rw [Matrix.mul_assoc, hXN]
    simp only [← Matrix.mul_assoc]
    rw [P_sq, Matrix.one_mul]
  have hYN : Y⁻¹ * N = N₀ * Y⁻¹ := by
    calc Y⁻¹ * N = Y⁻¹ * (N * Y) * Y⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ uY, Matrix.mul_one]
      _ = N₀ * Y⁻¹ := by rw [← hc, Matrix.nonsing_inv_mul_cancel_left _ _ uY]
  refine ⟨Pm i₀ * (Y⁻¹ * (Pm i₀ * X) * Y),
    comp (orth_P i₀) (comp (comp hYi (comp (orth_P i₀) hX)) hY), ?_, ?_⟩
  · have : (Y⁻¹).det * Y.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ uY, Matrix.det_one]
    simp only [Matrix.det_mul, det_P, hd]
    linear_combination this
  · have hW : Y⁻¹ * (Pm i₀ * X) * Y * N₀ = N₀ * (Y⁻¹ * (Pm i₀ * X) * Y) := by
      calc Y⁻¹ * (Pm i₀ * X) * Y * N₀ = Y⁻¹ * (Pm i₀ * X * N) * Y := by
            rw [Matrix.mul_assoc _ Y, hc]; simp only [Matrix.mul_assoc]
        _ = Y⁻¹ * N * (Pm i₀ * X) * Y := by rw [hZ]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hYN]; simp only [Matrix.mul_assoc]
    rw [Matrix.mul_assoc, hW, Matrix.mul_assoc (Pm i₀ * N₀), ← Matrix.mul_assoc (Pm i₀) (Pm i₀),
      P_sq, Matrix.one_mul]
    simp only [Matrix.mul_assoc]

end VeryEven

end MovingFrames.Isometry

open MovingFrames.Isometry
#print axioms sqrt_poly
#print axioms isometry_of_conj
#print axioms conj_of_profile
#print axioms isometry_classification
#print axioms exists_witness
#print axioms very_even_splits
