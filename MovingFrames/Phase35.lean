import MovingFrames.Phase34

/-! Phase 35. The [2,…,2] very even obstruction in every SO(2n).

For N with S C_n(N) = c C_n(N), conjugation by an orthogonal X multiplies
c by det X. Take N₁ with image the Lagrangian span{e_0, …, e_(n−1)},
given by a skew invertible n×n block a. Then C_n(N₁) has the single
nonzero entry det a, and S C_n(N₁) = ε C_n(N₁). A reflection P flips the
sign, so P N₁ P is not SO-conjugate to N₁ unless 2 det a = 0. -/

namespace MovingFrames.Compound
open Module Set

variable {R : Type*} [CommRing R] {n : ℕ}

/-! ### The invariant (P40) -/

section Invariant

/-- The star on ⋀ⁿ R²ⁿ for the split form. -/
noncomputable abbrev star (n : ℕ) : Matrix (powersetCard (Fin (n + n)) n)
    (powersetCard (Fin (n + n)) n) R := compound n (split n) * H n n

/-- Conjugation by an orthogonal X multiplies the eigenvalue by det X. -/
theorem eigen_conj {X N : Matrix (Fin (n + n)) (Fin (n + n)) R}
    (hX : X.transpose * split n * X = split n) {c : R}
    (h : star n * compound n N = c • compound n N) :
    star n * compound n (X * N * X⁻¹) = (X.det * c) • compound n (X * N * X⁻¹) := by
  have hd : X.det * X.det = 1 := det_sq (split_sq n) hX
  have hs := star_commute n (split_sq n) hX
  -- S C X = det X • C X S
  have hs' : star (R := R) n * compound n X = X.det • (compound n X * star n) := by
    rw [hs, smul_smul, hd, one_smul]
  rw [compound_mul, compound_mul]
  calc star n * (compound n X * compound n N * compound n X⁻¹)
      = (star n * compound n X) * compound n N * compound n X⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = X.det • (compound n X * (star n * compound n N) * compound n X⁻¹) := by
        rw [hs', Matrix.smul_mul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    _ = (X.det * c) • (compound n X * compound n N * compound n X⁻¹) := by
        rw [h, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

end Invariant

/-! ### The construction (P39) -/

section Construction
variable (a : Matrix (Fin n) (Fin n) R)

/-- N₁ sends e_(n+j) to Σ_i a(i, j) e_i and kills the first n basis vectors. -/
def N₁ : Matrix (Fin (n + n)) (Fin (n + n)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 a 0 0)

omit [CommRing R] in
theorem natAdd_ne_castAdd (i j : Fin n) : Fin.natAdd n i ≠ Fin.castAdd n j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

omit [CommRing R] in
theorem natAdd_eq_iff (i j : Fin n) : Fin.natAdd n i = Fin.natAdd n j ↔ i = j := by
  constructor
  · intro h; have := congrArg Fin.val h
    simp only [Fin.val_natAdd] at this; exact Fin.ext (by omega)
  · rintro rfl; rfl

omit [CommRing R] in
theorem castAdd_eq_iff (i j : Fin n) : Fin.castAdd n i = Fin.castAdd n j ↔ i = j := by
  constructor
  · intro h; have := congrArg Fin.val h
    simp only [Fin.val_castAdd] at this; exact Fin.ext this
  · rintro rfl; rfl

theorem split_apply (i j : Fin (n + n)) :
    split (R := R) n i j = if j = pairing n i then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, eq_comm]

theorem split_eq : split (R := R) n =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 1 1 0) := by
  ext i j
  rw [split_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [pairing_castAdd, finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁,
      Matrix.zero_apply, (natAdd_ne_castAdd _ _).symm, ite_false]
  · simp only [pairing_castAdd, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂, natAdd_eq_iff,
      Matrix.one_apply, eq_comm]
  · simp only [pairing_natAdd, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₂₁, castAdd_eq_iff,
      Matrix.one_apply, eq_comm]
  · simp only [pairing_natAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, natAdd_ne_castAdd, ite_false]

theorem lie_N₁ (ha : a.transpose = -a) :
    (N₁ a).transpose * split n + split n * N₁ a = 0 := by
  rw [split_eq, N₁, Matrix.transpose_reindex, ← Matrix.coe_reindexLinearEquiv R R,
    Matrix.reindexLinearEquiv_mul, Matrix.reindexLinearEquiv_mul, ← map_add,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [ha]
  simp [Matrix.fromBlocks_add]

theorem sq_N₁ : N₁ a * N₁ a = 0 := by
  rw [N₁, ← Matrix.coe_reindexLinearEquiv R R, Matrix.reindexLinearEquiv_mul,
    Matrix.fromBlocks_multiply]
  simp

end Construction

/-! ### The reflection -/

section Reflection
variable (i₀ : Fin n)

/-- The swap of e_(i₀) and e_(n+i₀). -/
def swp : Equiv.Perm (Fin (n + n)) := Equiv.swap (Fin.castAdd n i₀) (Fin.natAdd n i₀)

abbrev Pm : Matrix (Fin (n + n)) (Fin (n + n)) R := (swp i₀).permMatrix R

theorem swp_pairing : swp i₀ * pairing n * swp i₀ = pairing n := by
  ext x
  refine Fin.addCases (fun k => ?_) (fun k => ?_) x
  · by_cases h : k = i₀
    · subst h
      simp only [swp, Equiv.Perm.mul_apply, Equiv.swap_apply_left, pairing_natAdd,
        pairing_castAdd]
    · have h1 : Fin.castAdd n k ≠ Fin.castAdd n i₀ := fun e => h ((castAdd_eq_iff _ _).mp e)
      have h2 : Fin.castAdd n k ≠ Fin.natAdd n i₀ := fun e => natAdd_ne_castAdd _ _ e.symm
      have h3 : Fin.natAdd n k ≠ Fin.castAdd n i₀ := natAdd_ne_castAdd _ _
      have h4 : Fin.natAdd n k ≠ Fin.natAdd n i₀ := fun e => h ((natAdd_eq_iff _ _).mp e)
      simp only [swp, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, pairing_castAdd,
        Equiv.swap_apply_of_ne_of_ne h3 h4]
  · by_cases h : k = i₀
    · subst h
      simp only [swp, Equiv.Perm.mul_apply, Equiv.swap_apply_right, pairing_castAdd,
        pairing_natAdd]
    · have h1 : Fin.natAdd n k ≠ Fin.castAdd n i₀ := natAdd_ne_castAdd _ _
      have h2 : Fin.natAdd n k ≠ Fin.natAdd n i₀ := fun e => h ((natAdd_eq_iff _ _).mp e)
      have h3 : Fin.castAdd n k ≠ Fin.castAdd n i₀ := fun e => h ((castAdd_eq_iff _ _).mp e)
      have h4 : Fin.castAdd n k ≠ Fin.natAdd n i₀ := fun e => natAdd_ne_castAdd _ _ e.symm
      simp only [swp, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, pairing_natAdd,
        Equiv.swap_apply_of_ne_of_ne h3 h4]

theorem orth_P : (Pm (R := R) i₀).transpose * split n * Pm i₀ = split n := by
  rw [Matrix.transpose_permMatrix, swp, Equiv.swap_inv, ← swp, ← Matrix.permMatrix_mul,
    ← Matrix.permMatrix_mul, ← mul_assoc, swp_pairing]

theorem det_P : (Pm (R := R) i₀).det = -1 := by
  rw [Matrix.det_permutation, swp, Equiv.Perm.sign_swap (fun e => natAdd_ne_castAdd _ _ e.symm)]
  simp

theorem P_sq : Pm (R := R) i₀ * Pm i₀ = 1 := by
  rw [← Matrix.permMatrix_mul, swp, Equiv.swap_mul_self, Matrix.permMatrix_one]

theorem P_inv : (Pm (R := R) i₀)⁻¹ = Pm i₀ := Matrix.inv_eq_left_inv (P_sq i₀)

end Reflection

/-! ### The computation (P41) -/

section Computation

/-- The first n coordinates, and the last n. -/
def low (n : ℕ) : powersetCard (Fin (n + n)) n := powersetCard.ofFinEmbEquiv (Fin.castAddOrderEmb n)
def high (n : ℕ) : powersetCard (Fin (n + n)) n := powersetCard.ofFinEmbEquiv (Fin.natAddOrderEmb n)

theorem emb_low : emb n (low n) = Fin.castAdd n := by
  unfold emb low; funext j; rw [Equiv.symm_apply_apply]; rfl

theorem emb_high : emb n (high n) = Fin.natAdd n := by
  unfold emb high; funext j; rw [Equiv.symm_apply_apply]; rfl

theorem mem_low (k : Fin n) : Fin.castAdd n k ∈ (low n).val :=
  (powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).mpr ⟨k, rfl⟩

theorem mem_high (k : Fin n) : Fin.natAdd n k ∈ (high n).val :=
  (powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).mpr ⟨k, rfl⟩

theorem not_mem_low (k : Fin n) : Fin.natAdd n k ∉ (low n).val := by
  intro h
  obtain ⟨j, hj⟩ := (powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).mp h
  exact natAdd_ne_castAdd _ _ hj.symm

theorem not_mem_high (k : Fin n) : Fin.castAdd n k ∉ (high n).val := by
  intro h
  obtain ⟨j, hj⟩ := (powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).mp h
  exact natAdd_ne_castAdd _ _ hj

theorem eq_of_subset' {s t : powersetCard (Fin (n + n)) n} (h : s.val ⊆ t.val) : s = t :=
  Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [powersetCard.card_eq, powersetCard.card_eq]))

/-- A subset other than low contains some e_(n+k). -/
theorem exists_natAdd {s : powersetCard (Fin (n + n)) n} (hs : s ≠ low n) :
    ∃ k, Fin.natAdd n k ∈ s.val := by
  by_contra hc
  push Not at hc
  apply hs
  apply eq_of_subset'
  intro i hi
  refine Fin.addCases (motive := fun i => i ∈ s.val → i ∈ (low n).val) (fun k _ => mem_low k)
    (fun k h => absurd h (hc k)) i hi

theorem exists_castAdd {s : powersetCard (Fin (n + n)) n} (hs : s ≠ high n) :
    ∃ k, Fin.castAdd n k ∈ s.val := by
  by_contra hc
  push Not at hc
  apply hs
  apply eq_of_subset'
  intro i hi
  refine Fin.addCases (motive := fun i => i ∈ s.val → i ∈ (high n).val)
    (fun k h => absurd h (hc k)) (fun k _ => mem_high k) i hi

theorem emb_hit {s : powersetCard (Fin (n + n)) n} {i : Fin (n + n)} (h : i ∈ s.val) :
    ∃ r, emb n s r = i :=
  (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr h

theorem cpl_low : cpl (low n) = high n := by
  apply Subtype.ext
  ext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [cpl, Finset.mem_compl, not_mem_high k, iff_false, not_not]
    exact mem_low k
  · simp only [cpl, Finset.mem_compl, not_mem_low k, not_false_eq_true, true_iff]
    exact mem_high k

theorem cpl_cpl (s : powersetCard (Fin (n + n)) n) : cpl (cpl s) = s :=
  Subtype.ext (compl_compl _)

variable (a : Matrix (Fin n) (Fin n) R)

theorem N₁_natAdd_row (k : Fin n) (j : Fin (n + n)) : N₁ a (Fin.natAdd n k) j = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [N₁, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

theorem N₁_castAdd_col (i : Fin (n + n)) (k : Fin n) : N₁ a i (Fin.castAdd n k) = 0 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [N₁, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

/-- C_n(N₁) has the single nonzero entry det a, at (low, high). -/
theorem compound_N₁ (s t : powersetCard (Fin (n + n)) n) :
    compound n (N₁ a) s t = if s = low n ∧ t = high n then a.det else 0 := by
  rw [compound_apply]
  by_cases hs : s = low n
  · by_cases ht : t = high n
    · subst hs; subst ht
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩), emb_low, emb_high]
      congr 1
      ext i j
      simp only [Matrix.submatrix_apply, N₁, Matrix.reindex_apply,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
        Matrix.fromBlocks_apply₁₂]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht h.2))]
      obtain ⟨k, hk⟩ := exists_castAdd ht
      obtain ⟨r, hr⟩ := emb_hit hk
      exact Matrix.det_eq_zero_of_column_eq_zero r fun i => by
        rw [Matrix.submatrix_apply, hr, N₁_castAdd_col]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hs h.1))]
    obtain ⟨k, hk⟩ := exists_natAdd hs
    obtain ⟨r, hr⟩ := emb_hit hk
    exact Matrix.det_eq_zero_of_row_eq_zero r fun j => by
      rw [Matrix.submatrix_apply, hr, N₁_natAdd_row]

end Computation

section Star

theorem compound_split_high (u : powersetCard (Fin (n + n)) n) :
    compound n (split (R := R) n) u (high n) = if u = low n then 1 else 0 := by
  rw [compound_apply]
  split_ifs with hu
  · subst hu
    rw [emb_low, emb_high]
    convert Matrix.det_one (R := R) (n := Fin n)
    ext i j
    simp only [Matrix.submatrix_apply, split_apply, pairing_castAdd, natAdd_eq_iff,
      Matrix.one_apply, eq_comm]
  · obtain ⟨k, hk⟩ := exists_natAdd hu
    obtain ⟨r, hr⟩ := emb_hit hk
    refine Matrix.det_eq_zero_of_row_eq_zero r fun j => ?_
    rw [Matrix.submatrix_apply, hr, emb_high, split_apply, pairing_natAdd,
      ite_eq_right_of_eq_false _ _ (eq_false (natAdd_ne_castAdd _ _))]

theorem H_high_low : H (R := R) n n (high n) (low n) = eps n := by
  apply top_coeff (m := n + n)
  rw [← wedge]
  simp only [coe_basis_ιMulti, emb_low, emb_high]
  rw [emb_top, Function.comp_id, ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm,
    ExteriorAlgebra.ιMulti_mul_ιMulti]
  have hb : Fin.append (Pi.basisFun R (Fin (n + n)) ∘ Fin.castAdd n)
      (Pi.basisFun R (Fin (n + n)) ∘ Fin.natAdd n) = Pi.basisFun R (Fin (n + n)) :=
    Fin.append_castAdd_natAdd
  rw [hb, eps, Units.smul_def, Int.cast_smul_eq_zsmul]

theorem star_low (u : powersetCard (Fin (n + n)) n) :
    star (R := R) n u (low n) = if u = low n then eps n else 0 := by
  rw [star, Matrix.mul_apply, Fintype.sum_eq_single (high n) (fun w hw => by
    rw [H_off (s := w) (u := low n) (fun h => hw (by rw [← cpl_low, h, cpl_cpl])), mul_zero]),
    compound_split_high, H_high_low]
  split_ifs <;> simp

variable (a : Matrix (Fin n) (Fin n) R)

/-- P41: C_n(N₁) is an eigenvector of the star, with eigenvalue ε. -/
theorem star_N₁ : star (R := R) n * compound n (N₁ a) = eps (R := R) n • compound n (N₁ a) := by
  ext u t
  rw [Matrix.mul_apply, Fintype.sum_eq_single (low n) (fun s hs => by
    rw [compound_N₁, ite_eq_right_of_eq_false _ _ (eq_false (fun h => hs h.1)), mul_zero]),
    star_low, Matrix.smul_apply, compound_N₁, compound_N₁, smul_eq_mul]
  by_cases hu : u = low n <;> by_cases ht : t = high n <;> simp [hu, ht]

/-- P42: the [2,…,2] obstruction in every SO(2n). If a is skew with
2 det a ≠ 0, then N₁ and its reflection P N₁ P have the same layers
(Phase 28) but are not conjugate under SO(G). -/
theorem not_SO_conjugate_general (i₀ : Fin n) (two : (2 : R) * a.det ≠ 0) :
    ¬ ∃ X : Matrix (Fin (n + n)) (Fin (n + n)) R, X.transpose * split n * X = split n ∧
      X.det = 1 ∧ X * N₁ a = (Pm i₀ * N₁ a * Pm i₀) * X := by
  rintro ⟨X, hX, hdet, hconj⟩
  have hu : IsUnit X.det := by rw [hdet]; exact isUnit_one
  have hN₂ : Pm i₀ * N₁ a * Pm i₀ = X * N₁ a * X⁻¹ := by
    rw [hconj, Matrix.mul_assoc (Pm i₀ * N₁ a * Pm i₀) X X⁻¹, Matrix.mul_nonsing_inv X hu,
      Matrix.mul_one]
  have e₁ := eigen_conj (orth_P (R := R) i₀) (star_N₁ a)
  rw [P_inv, det_P, neg_one_mul] at e₁
  have e₂ := eigen_conj hX (star_N₁ a)
  rw [← hN₂, hdet, one_mul] at e₂
  -- so 2 ε C(P N₁ P) = 0; conjugate back by P
  have z : (2 * eps (R := R) n) • compound n (Pm (R := R) i₀ * N₁ a * Pm i₀) = 0 := by
    have := e₂.symm.trans e₁
    rw [neg_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
    rw [two_mul]; exact this
  have back : compound n (N₁ a) = compound n (Pm (R := R) i₀) *
      compound n (Pm i₀ * N₁ a * Pm i₀) * compound n (Pm i₀) := by
    have h : Pm (R := R) i₀ * (Pm i₀ * N₁ a * Pm i₀) * Pm i₀ = N₁ a := by
      rw [show Pm (R := R) i₀ * (Pm i₀ * N₁ a * Pm i₀) * Pm i₀ =
          (Pm i₀ * Pm i₀) * N₁ a * (Pm i₀ * Pm i₀) by simp only [Matrix.mul_assoc],
        P_sq, Matrix.one_mul, Matrix.mul_one]
    rw [← compound_mul, ← compound_mul, h]
  have z' : (2 * eps (R := R) n) • compound n (N₁ a) = 0 := by
    rw [back, ← Matrix.smul_mul, ← Matrix.mul_smul, z, Matrix.mul_zero, Matrix.zero_mul]
  have entry := congrFun (congrFun z' (low n)) (high n)
  rw [Matrix.smul_apply, compound_N₁, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩),
    Matrix.zero_apply, smul_eq_mul] at entry
  apply two
  have h2 : eps (R := R) n * (2 * eps n * a.det) = 0 := by rw [entry, mul_zero]
  calc 2 * a.det = (eps (R := R) n * eps n) * (2 * a.det) := by rw [eps_sq, one_mul]
    _ = eps n * (2 * eps n * a.det) := by ring
    _ = 0 := h2

end Star

/-! ### Instances in every SO(4m) -/

section Instances
variable (m : ℕ)

/-- The standard skew block [[0, 1], [−1, 0]] of size 2m. -/
def J : Matrix (Fin (m + m)) (Fin (m + m)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 1 (-1) 0)

theorem J_skew : (J (R := R) m).transpose = -J m := by
  rw [J, Matrix.transpose_reindex, Matrix.fromBlocks_transpose]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.neg_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

theorem J_det : IsUnit (J (R := R) m).det := by
  have e : (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) =
      Matrix.fromBlocks 0 1 1 0 * Matrix.fromBlocks (-1) 0 0 1 := by
    rw [Matrix.fromBlocks_multiply]; simp
  rw [J, Matrix.det_reindex_self, e, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one]
  have h1 : (Matrix.fromBlocks 0 1 1 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R).det =
      eps m := by
    rw [← det_split (R := R) (n := m), split_eq, Matrix.det_reindex_self]
  rw [h1]
  refine IsUnit.mul ⟨⟨eps m, eps m, eps_sq, eps_sq⟩, rfl⟩ ?_
  rw [Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin]
  exact (isUnit_neg_one (α := R)).pow m

/-- The [2,…,2] obstruction in SO(4m), for every m, over any commutative
ring with 2 ≠ 0. -/
theorem very_even_obstruction (i₀ : Fin (m + m)) (two : (2 : R) ≠ 0) :
    ¬ ∃ X : Matrix (Fin ((m + m) + (m + m))) (Fin ((m + m) + (m + m))) R,
      X.transpose * split (m + m) * X = split (m + m) ∧ X.det = 1 ∧
      X * N₁ (J m) = (Pm i₀ * N₁ (J m) * Pm i₀) * X := by
  apply not_SO_conjugate_general
  obtain ⟨u, hu⟩ := J_det (R := R) m
  rw [← hu]
  intro h
  apply two
  calc (2 : R) = 2 * (u : R) * (u⁻¹ : Rˣ) := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = 0 := by rw [h, zero_mul]

end Instances

end MovingFrames.Compound

open MovingFrames.Compound
#print axioms eigen_conj
#print axioms lie_N₁
#print axioms star_N₁
#print axioms not_SO_conjugate_general
#print axioms J_det
#print axioms very_even_obstruction

