import MovingFrames.Phase51
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block

/-! Phase 52. Over any field with 2 ≠ 0, a nilpotent of 𝔰𝔬(2n) fails to be SO-conjugate to its
reflection iff all its Jordan chains have even length. -/

namespace MovingFrames.Parity
open Module MovingFrames.Canon MovingFrames.Jordan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-! ### Isometries preserving a Lagrangian (P83) -/

theorem det_of_lagrangian (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (Y : Module.End K V) (hY : ∀ x y, B (Y x) (Y y) = B x y) (L : Submodule K V)
    (iso : ∀ u ∈ L, ∀ w ∈ L, B u w = 0) (hd : 2 * finrank K L = finrank K V)
    (hL : ∀ u ∈ L, Y u ∈ L) : LinearMap.det Y = 1 := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
  have hr : finrank K C = finrank K L := by
    have := Submodule.finrank_add_eq_of_isCompl hC; omega
  let bL := Module.finBasis K L
  let bC := Module.finBasisOfFinrankEq K C hr
  let b := (bL.prod bC).map (Submodule.prodEquivOfIsCompl L C hC)
  have bl : ∀ i, b (Sum.inl i) = bL i := fun i => by simp [b]
  have h21 : (LinearMap.toMatrix b b Y).toBlocks₂₁ = 0 := by
    ext i j
    rw [Matrix.toBlocks₂₁, Matrix.of_apply, LinearMap.toMatrix_apply, bl]
    have : (Submodule.prodEquivOfIsCompl L C hC).symm (Y (bL j)) =
        (⟨Y (bL j), hL _ (bL j).2⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left L C hC ⟨Y (bL j), hL _ (bL j).2⟩
    rw [Basis.map_repr, LinearEquiv.trans_apply, this]
    simp
  have g11 : (LinearMap.BilinForm.toMatrix b B).toBlocks₁₁ = 0 := by
    ext i j
    rw [Matrix.toBlocks₁₁, Matrix.of_apply, LinearMap.BilinForm.toMatrix_apply, bl, bl]
    exact iso _ (bL i).2 _ (bL j).2
  have hG : LinearMap.BilinForm.toMatrix b B = (LinearMap.toMatrix b b Y).transpose *
      LinearMap.BilinForm.toMatrix b B * LinearMap.toMatrix b b Y := by
    rw [← LinearMap.BilinForm.toMatrix_comp]
    congr 1
    ext x y
    exact (hY x y).symm
  have hdet := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB
  rw [← LinearMap.det_toMatrix b]
  generalize LinearMap.toMatrix b b Y = M at h21 hG ⊢
  generalize LinearMap.BilinForm.toMatrix b B = G at g11 hG hdet
  rw [← Matrix.fromBlocks_toBlocks G, ← Matrix.fromBlocks_toBlocks M, h21, g11,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj] at hG
  have e := hG.2.1
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at e
  have hS : G.toBlocks₁₂.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hdet
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨Sum.elim v 0, fun h => hv ?_, ?_⟩
    · ext i; exact congrFun h (Sum.inl i)
    · rw [← Matrix.fromBlocks_toBlocks G, g11, Matrix.vecMul_fromBlocks]
      ext x; cases x <;> simp [hz]
  have e' := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e'
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  apply mul_right_cancel₀ hS
  linear_combination -e'

/-! ### All chains even (P84) -/

omit [FiniteDimensional K V] in
theorem canon_stable {N Y : Module.End K V} (h : Commute Y N) :
    ∀ u ∈ canon N, Y u ∈ canon N := by
  have : (canon N).map Y ≤ canon N := by
    rw [canon, Submodule.map_iSup]
    refine iSup_mono fun i => ?_
    have hc : ∀ x, Y ((N ^ i) x) = (N ^ i) (Y x) := fun x => by
      rw [← Module.End.mul_apply, (h.pow_right i).eq, Module.End.mul_apply]
    rintro _ ⟨_, ⟨⟨x, rfl⟩, hx⟩, rfl⟩
    refine ⟨⟨Y x, (hc x).symm⟩, ?_⟩
    show (N ^ i) (Y ((N ^ i) x)) = 0
    rw [← hc, LinearMap.mem_ker.1 hx, map_zero]
  exact fun u hu => this (Submodule.mem_map_of_mem hu)

theorem canon_large {ι : Type} [Fintype ι] {len : ι → ℕ} {N : Module.End K V}
    {b : Basis (Σ i, Fin (len i)) K V} (hb : IsJordan len N b) (he : ∀ i, Even (len i)) :
    finrank K V ≤ 2 * finrank K (canon N) := by
  let g : (Σ i, Fin (len i / 2)) → Σ i, Fin (len i) :=
    fun x => ⟨x.1, ⟨x.2.val + len x.1 / 2, by have := x.2.isLt; omega⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    have := congrArg Fin.val (eq_of_heq e)
    simp only at this
    obtain rfl : j = j' := Fin.ext (by omega)
    rfl
  have hle : Submodule.span K (Set.range (b ∘ g)) ≤ canon N := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem (len i / 2) ⟨⟨b ⟨i, ⟨j.val, by omega⟩⟩, ?_⟩, ?_⟩
    · rw [pow_jordan len hb]
      have hj : j.val + len i / 2 < len i := by have := j.isLt; omega
      simp only [hj, ↓reduceDIte]; rfl
    · show (N ^ (len i / 2)) (b ⟨i, ⟨j.val + len i / 2, _⟩⟩) = 0
      rw [pow_jordan len hb]
      obtain ⟨c, hc⟩ := he i
      have hj : ¬ j.val + len i / 2 + len i / 2 < len i := by omega
      simp only [hj, ↓reduceDIte]
  have h₁ := Submodule.finrank_mono hle
  rw [finrank_span_eq_card (b.linearIndependent.comp g hg), Fintype.card_sigma] at h₁
  rw [finrank_eq_card_basis b, Fintype.card_sigma]
  simp only [Fintype.card_fin] at h₁ ⊢
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left 2 h₁)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by obtain ⟨c, hc⟩ := he i; omega

/-- P84: with all chains even, isometries commuting with N have determinant 1. -/
theorem det_of_even (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) {N Y : Module.End K V}
    (h : ∀ x y, B (N x) y = -B x (N y)) (hY : ∀ x y, B (Y x) (Y y) = B x y) (hc : Commute Y N)
    {ι : Type} [Fintype ι] {len : ι → ℕ} {b : Basis (Σ i, Fin (len i)) K V}
    (hb : IsJordan len N b) (he : ∀ i, Even (len i)) : LinearMap.det Y = 1 :=
  det_of_lagrangian B hB Y hY (canon N) (fun _ hu _ hw => canon_isotropic B N h hu hw)
    (le_antisymm (canon_half B hB N h) (canon_large hb he)) (canon_stable hc)

/-! ### An odd chain (P85) -/

/-- An odd chain length d gives x with Nᵈx = 0 and B(x, Nᵈ⁻¹x) ≠ 0. -/
theorem exists_anisotropic (two : (2 : K) ≠ 0) (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (hs : B.IsSymm) {N : Module.End K V}
    (h : ∀ x y, B (N x) y = -B x (N y)) {ι : Type} [Fintype ι] {len : ι → ℕ}
    {b : Basis (Σ i, Fin (len i)) K V} (hb : IsJordan len N b) {i : ι} {c : ℕ}
    (hi : len i = 2 * c + 1) :
    ∃ x, (N ^ (2 * c + 1)) x = 0 ∧ B x ((N ^ (2 * c)) x) ≠ 0 := by
  classical
  by_contra hne
  push Not at hne
  have sym : ∀ x y, B y ((N ^ (2 * c)) x) = B x ((N ^ (2 * c)) y) := by
    intro x y
    rw [skew_pow' B N h, pow_mul, neg_one_sq, one_pow, one_mul]
    exact hs.eq _ _
  have pol : ∀ x y, (N ^ (2 * c + 1)) x = 0 → (N ^ (2 * c + 1)) y = 0 →
      B x ((N ^ (2 * c)) y) = 0 := by
    intro x y hx hy
    have e := hne (x + y) (by rw [map_add, hx, hy, add_zero])
    simp only [map_add, LinearMap.add_apply, hne x hx, hne y hy, sym x y] at e
    have : (2 : K) * B x ((N ^ (2 * c)) y) = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left two
  let y := b ⟨i, ⟨0, by omega⟩⟩
  have hy : (N ^ (2 * c)) y = b ⟨i, ⟨2 * c, by omega⟩⟩ := by
    rw [pow_jordan len hb]
    have : 2 * c < len i := by omega
    simp only [zero_add, this, ↓reduceDIte]
  have hy0 : (N ^ (2 * c + 1)) y = 0 := by
    rw [pow_jordan len hb]
    have : ¬ 0 + (2 * c + 1) < len i := by omega
    simp only [this, ↓reduceDIte]
  have hmem : (N ^ (2 * c)) y ∈ LinearMap.range (N ^ (2 * c + 1)) := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hB hs.isRefl
      (LinearMap.range (N ^ (2 * c + 1)))]
    intro x hx
    refine pol x y (LinearMap.ker_eq_bot'.1 hB.ker_eq_bot _ ?_) hy0
    ext v
    have := hx _ ⟨v, rfl⟩
    change B ((N ^ (2 * c + 1)) v) x = 0 at this
    rw [skew_pow B N h] at this
    have e := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    rw [LinearMap.zero_apply, ← e]
    exact hs.eq _ _
  obtain ⟨v, hv⟩ := hmem
  have zero : ∀ v, b.repr ((N ^ (2 * c + 1)) v) ⟨i, ⟨2 * c, by omega⟩⟩ = 0 := by
    intro v
    have : (Finsupp.lapply ⟨i, ⟨2 * c, by omega⟩⟩ ∘ₗ b.repr.toLinearMap ∘ₗ
        (N ^ (2 * c + 1)) : V →ₗ[K] K) = 0 := by
      apply b.ext
      rintro ⟨i', j⟩
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearEquiv.coe_coe,
        Finsupp.lapply_apply]
      rw [pow_jordan len hb]
      split_ifs with hj
      · rw [b.repr_self, Finsupp.single_apply, ite_eq_right_iff]
        intro e
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
        have := congrArg Fin.val (eq_of_heq e)
        simp only at this; omega
      · simp
    exact LinearMap.congr_fun this v
  have := zero v
  rw [hv, hy, b.repr_self, Finsupp.single_eq_same] at this
  exact one_ne_zero this

/-! ### The involution attached to an odd chain -/

section Matrix
open MovingFrames.Compound
variable {n : ℕ}

theorem exists_det_neg {G N : Matrix (Fin n) (Fin n) K} (hG : G.transpose = G)
    (hN : N.transpose * G + G * N = 0) {c : ℕ} (x : Fin n → K)
    (h0 : Matrix.mulVec (N ^ (2 * c + 1)) x = 0)
    (h1 : x ⬝ᵥ Matrix.mulVec G (Matrix.mulVec (N ^ (2 * c)) x) ≠ 0) :
    ∃ Y : Matrix (Fin n) (Fin n) K, Y.transpose * G * Y = G ∧ Y.det = -1 ∧ Y * N = N * Y := by
  let X : Matrix (Fin n) (Fin (2 * c + 1)) K := Matrix.of fun r k => Matrix.mulVec (N ^ k.val) x r
  let J : Matrix (Fin (2 * c + 1)) (Fin (2 * c + 1)) K := S (2 * c)
  have big : ∀ m, 2 * c + 1 ≤ m → Matrix.mulVec (N ^ m) x = 0 := by
    intro m hm
    rw [← Nat.sub_add_cancel hm, pow_add, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have NX : N * X = X * J := by
    ext r k
    have l : (N * X) r k = Matrix.mulVec (N ^ (k.val + 1)) x r := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
    rw [l, Matrix.mul_apply]
    simp only [J, S_apply, mul_ite, mul_one, mul_zero]
    by_cases hk : k.val + 1 < 2 * c + 1
    · rw [Finset.sum_eq_single ⟨k.val + 1, hk⟩]
      · simp [X]
      · intro m _ hm
        have : m.val ≠ k.val + 1 := fun e => hm (Fin.ext e)
        simp only [this, ↓reduceIte]
      · simp
    · rw [big _ (by omega), Finset.sum_eq_zero]
      · rfl
      · intro m _
        have : m.val ≠ k.val + 1 := by omega
        simp only [this, ↓reduceIte]
  obtain ⟨g, hg⟩ : ∃ g, g = X.transpose * G * X := ⟨_, rfl⟩
  have gent : ∀ j k : Fin (2 * c + 1), g j k =
      (-1) ^ j.val * (x ⬝ᵥ Matrix.mulVec G (Matrix.mulVec (N ^ (j.val + k.val)) x)) := by
    intro j k
    have e : g j k = Matrix.mulVec (N ^ j.val) x ⬝ᵥ
        Matrix.mulVec G (Matrix.mulVec (N ^ k.val) x) := by
      rw [hg, Matrix.mul_assoc]; rfl
    rw [e, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      lie_pow hN, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ (N ^ j.val), ← pow_add]
  have ug : IsUnit g.det := by
    have tri : (g.submatrix id Fin.revPerm).IsUpperTriangular := by
      intro j k hjk
      have hjk : k < j := hjk
      rw [Matrix.submatrix_apply, gent, big, Matrix.mulVec_zero, dotProduct_zero, mul_zero]
      have := Fin.val_rev k
      simp only [id, Fin.revPerm_apply, this]
      have : k.val < j.val := hjk
      omega
    have hd := Matrix.det_of_isUpperTriangular tri
    rw [Matrix.det_permute'] at hd
    have hne : ∏ i, g.submatrix id Fin.revPerm i i ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      have hi : i.val + (Fin.revPerm i).val = 2 * c := by
        have := Fin.val_rev i
        rw [Fin.revPerm_apply, this]; have := i.isLt; omega
      rw [Matrix.submatrix_apply, id, gent, hi]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h1
    refine isUnit_iff_ne_zero.2 fun h => hne ?_
    rw [← hd, h, mul_zero]
  have gt : g.transpose = g := by
    rw [hg]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hG, Matrix.mul_assoc]
  have sN : N.transpose * G = -(G * N) := eq_neg_of_add_eq_zero_left hN
  have AN : X.transpose * G * N = -(J.transpose * (X.transpose * G)) := by
    have e := congrArg Matrix.transpose NX
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at e
    rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, Matrix.mul_assoc, sN, Matrix.mul_neg, neg_neg]
  have gJ : g * J = -(J.transpose * g) := by
    rw [hg, Matrix.mul_assoc _ X, ← NX, ← Matrix.mul_assoc, AN]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
  have Jg : J * g⁻¹ = -(g⁻¹ * J.transpose) := by
    calc J * g⁻¹ = g⁻¹ * (g * J) * g⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ ug]
      _ = -(g⁻¹ * J.transpose) := by
        rw [gJ]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv _ ug, Matrix.mul_one]
  obtain ⟨W, hW⟩ : ∃ W, W = X * (g⁻¹ * (X.transpose * G)) := ⟨_, rfl⟩
  have WW : W * W = W := by
    calc W * W = X * (g⁻¹ * (X.transpose * G * X) * (g⁻¹ * (X.transpose * G))) := by
          rw [hW]; simp only [Matrix.mul_assoc]
      _ = W := by rw [← hg, Matrix.nonsing_inv_mul _ ug, Matrix.one_mul, hW]
  have WG : W.transpose * G = G * W := by
    rw [hW]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hG,
      Matrix.transpose_nonsing_inv, gt, Matrix.mul_assoc]
  have NW : N * W = W * N := by
    calc N * W = X * (J * g⁻¹) * (X.transpose * G) := by
          rw [hW, ← Matrix.mul_assoc, NX]; simp only [Matrix.mul_assoc]
      _ = X * (g⁻¹ * (X.transpose * G * N)) := by
          rw [Jg, AN]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = W * N := by rw [hW]; simp only [Matrix.mul_assoc]
  refine ⟨1 - (2 : K) • W, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.smul_mul, WG, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, WW]
    module
  · have : (1 : Matrix (Fin n) (Fin n) K) - (2 : K) • W =
        1 - X * ((2 : K) • (g⁻¹ * (X.transpose * G))) := by rw [hW, Matrix.mul_smul]
    rw [this, Matrix.det_one_sub_mul_comm, Matrix.smul_mul, Matrix.mul_assoc, ← hg,
      Matrix.nonsing_inv_mul _ ug]
    have : (1 : Matrix (Fin (2 * c + 1)) (Fin (2 * c + 1)) K) - (2 : K) • 1 = -1 := by module
    rw [this, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, pow_succ, pow_mul]
    simp
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, NW, Matrix.one_mul,
      Matrix.mul_one]

/-! ### The dichotomy (P86) -/

theorem toBilin'_symm {G : Matrix (Fin n) (Fin n) K} (hG : G.transpose = G) :
    (Matrix.toBilin' G).IsSymm := by
  refine ⟨fun x y => ?_⟩
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hG, dotProduct_comm]

theorem toBilin'_isometry {G Y : Matrix (Fin n) (Fin n) K} (hY : Y.transpose * G * Y = G)
    (x y : Fin n → K) :
    Matrix.toBilin' G (Matrix.toLin' Y x) (Matrix.toLin' Y y) = Matrix.toBilin' G x y := by
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.toLin'_apply, Matrix.toLin'_apply,
    ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hY]

theorem isometry_mul {G A B : Matrix (Fin n) (Fin n) K} (hA : A.transpose * G * A = G)
    (hB : B.transpose * G * B = G) : (A * B).transpose * G * (A * B) = G := by
  calc (A * B).transpose * G * (A * B) = B.transpose * (A.transpose * G * A) * B := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = G := by rw [hA, hB]

/-- P86: over any field with 2 ≠ 0, a nilpotent N of 𝔰𝔬(2n) with Jordan chains of lengths len
fails to be SO-conjugate to its reflection PNP iff every chain length is even. -/
theorem splits_iff (two : (2 : K) ≠ 0) (i₀ : Fin n) (N : Matrix (Fin (n + n)) (Fin (n + n)) K)
    (hN : N.transpose * split n + split n * N = 0) {ι : Type} [Fintype ι] {len : ι → ℕ}
    {b : Basis (Σ i, Fin (len i)) K (Fin (n + n) → K)}
    (hb : IsJordan len (Matrix.toLin' N) b) :
    (¬ ∃ X : Matrix (Fin (n + n)) (Fin (n + n)) K, X.transpose * split n * X = split n ∧
      X.det = 1 ∧ X * N = (Pm i₀ * N * Pm i₀) * X) ↔ ∀ i, Even (len i) := by
  have ndg : (Matrix.toBilin' (split (R := K) n)).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _
      ((Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (split_sq n))).ne_zero
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.1 hi
    obtain ⟨x, hx0, hx1⟩ := exists_anisotropic two _ ndg (toBilin'_symm split_transpose)
      (skew_of_lie _ _ hN) hb hc
    rw [toLin'_pow, Matrix.toLin'_apply] at hx0
    rw [toLin'_pow, Matrix.toLin'_apply, Matrix.toBilin'_apply'] at hx1
    obtain ⟨Y, hY, hd, hYN⟩ := exists_det_neg split_transpose hN x hx0 hx1
    refine h ⟨Pm i₀ * Y, isometry_mul (orth_P i₀) hY, by rw [Matrix.det_mul, det_P, hd]; ring, ?_⟩
    rw [Matrix.mul_assoc, hYN, Matrix.mul_assoc (Pm i₀ * N), ← Matrix.mul_assoc (Pm i₀) (Pm i₀),
      P_sq, Matrix.one_mul, Matrix.mul_assoc]
  · rintro he ⟨X, hX, hd, hXN⟩
    have hc : Commute (Matrix.toLin' (Pm i₀ * X)) (Matrix.toLin' N) := by
      show Matrix.toLin' (Pm i₀ * X) * Matrix.toLin' N = Matrix.toLin' N * Matrix.toLin' (Pm i₀ * X)
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
        ← Matrix.toLin'_mul, Matrix.mul_assoc, hXN]
      simp only [← Matrix.mul_assoc]
      rw [P_sq, Matrix.one_mul]
    have := det_of_even _ ndg (skew_of_lie _ _ hN) (toBilin'_isometry (isometry_mul (orth_P i₀) hX)) hc hb he
    rw [LinearMap.det_toLin', Matrix.det_mul, det_P, hd, mul_one] at this
    exact two (by linear_combination -this)

end Matrix

end MovingFrames.Parity

open MovingFrames.Parity
#print axioms det_of_even
#print axioms exists_anisotropic
#print axioms exists_det_neg
#print axioms splits_iff
