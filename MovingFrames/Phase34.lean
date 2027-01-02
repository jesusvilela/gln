import MovingFrames.Phase33

/-! Phase 34. The star is an involution in every size: S² = 1 for the
split form of dimension 2n. Three facts combine with Laplace at X = G:
H Hᵀ = 1, because each n-subset pairs only with its complement;
Hᵀ = ε H with ε = (−1)^(n·n), by anticommutation in the exterior algebra;
and det G = ε, by swapping the two blocks of the top wedge. -/

namespace MovingFrames.Compound
open Module Set

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The complement of an n-subset of Fin (n + n). -/
def cpl (s : powersetCard (Fin (n + n)) n) : powersetCard (Fin (n + n)) n :=
  ⟨s.valᶜ, by
    rw [powersetCard.mem_iff, Finset.card_compl, Fintype.card_fin, powersetCard.card_eq]
    omega⟩

theorem eq_cpl {s u : powersetCard (Fin (n + n)) n} (h : Disjoint s.val u.val) : u = cpl s := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le (Finset.subset_compl_iff_disjoint_left.mpr h)
  show (s.valᶜ).card ≤ u.val.card
  rw [Finset.card_compl, Fintype.card_fin, powersetCard.card_eq, powersetCard.card_eq]
  omega

theorem disjoint_cpl (s : powersetCard (Fin (n + n)) n) : Disjoint s.val (cpl s).val :=
  disjoint_compl_right

theorem cpl_inj {s t : powersetCard (Fin (n + n)) n} (h : cpl s = cpl t) : s = t :=
  Subtype.ext (compl_injective (congrArg Subtype.val h))

theorem H_off {s u : powersetCard (Fin (n + n)) n} (h : u ≠ cpl s) : H (R := R) n n s u = 0 := by
  unfold H
  split_ifs with d
  · exact absurd (eq_cpl d) h
  · rfl

theorem H_sq (s : powersetCard (Fin (n + n)) n) :
    H (R := R) n n s (cpl s) * H n n s (cpl s) = 1 := by
  unfold H
  split_ifs with d
  · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  · exact absurd (disjoint_cpl s) d

theorem H_mul_transpose : H (R := R) n n * (H n n).transpose = 1 := by
  ext s t
  rw [Matrix.mul_apply, Fintype.sum_eq_single (cpl s) (fun u hu => by
    rw [H_off hu, zero_mul]), Matrix.transpose_apply, Matrix.one_apply]
  split_ifs with e
  · subst e; exact H_sq s
  · by_cases d : Disjoint t.val (cpl s).val
    · exact absurd (cpl_inj (eq_cpl d)) e
    · rw [H_off (s := t) (u := cpl s) (fun h' => d (by rw [h']; exact disjoint_cpl t)), mul_zero]

/-- ε = (−1)^(n·n) in R. -/
def eps (n : ℕ) : R := (((-1 : ℤˣ) ^ (n * n) : ℤˣ) : ℤ)

theorem eps_sq : eps (R := R) n * eps n = 1 := by
  unfold eps
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem basis_eq (m : ℕ) (s : powersetCard (Fin m) m) : s = top m := top_unique s

theorem coe_basis_ιMulti {m : ℕ} (k : ℕ) (s : powersetCard (Fin m) k) :
    (basis (R := R) k s : EA R m) =
      ExteriorAlgebra.ιMulti R k (Pi.basisFun R (Fin m) ∘ emb k s) := by
  rw [coe_basis]
  rfl

/-- Extract the coefficient of the top basis vector. -/
theorem top_coeff {m : ℕ} {a b : R}
    (h : a • (basis (R := R) m (top m) : EA R m) = b • (basis (R := R) m (top m) : EA R m)) :
    a = b := by
  have e : a • basis (R := R) m (top m) = b • basis (R := R) m (top m) :=
    Subtype.val_injective (by simpa only [Submodule.coe_smul] using h)
  have c := congrArg ((basis (R := R) m).coord (top m)) e
  simpa only [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] using c

theorem H_transpose : (H (R := R) n n).transpose = eps (R := R) n • H (R := R) n n := by
  ext s t
  rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  apply top_coeff (m := n + n)
  rw [← wedge, ← smul_smul, ← wedge]
  simp only [coe_basis_ιMulti]
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, eps, Units.smul_def, Int.cast_smul_eq_zsmul]

theorem pairing_castAdd (i : Fin n) : pairing n (Fin.castAdd n i) = Fin.natAdd n i := by
  simp [pairing]

theorem pairing_natAdd (i : Fin n) : pairing n (Fin.natAdd n i) = Fin.castAdd n i := by
  rw [pairing, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.trans_apply,
    Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left]

theorem pairing_self_inv : (pairing n).symm = pairing n := by
  rw [← Equiv.Perm.inv_def]
  exact inv_eq_of_mul_eq_one_right (pairing_sq n)

theorem toLin_split (j : Fin (n + n)) :
    Matrix.toLin' (split (R := R) n) (Pi.basisFun R (Fin (n + n)) j) =
      Pi.basisFun R (Fin (n + n)) (pairing n j) := by
  rw [Matrix.toLin'_apply, Matrix.permMatrix_mulVec]
  funext i
  simp only [Pi.basisFun_apply, Function.comp_apply, Pi.single_apply]
  congr 1
  apply propext
  constructor
  · intro h; rw [← h, ← Equiv.Perm.mul_apply, pairing_sq, Equiv.Perm.one_apply]
  · intro h; rw [h, ← Equiv.Perm.mul_apply, pairing_sq, Equiv.Perm.one_apply]

/-- The determinant of the split form is (−1)^(n·n). -/
theorem det_split : (split (R := R) n).det = eps n := by
  apply top_coeff (m := n + n)
  set e := Pi.basisFun R (Fin (n + n))
  have hv : (basis (R := R) (n + n) (top (n + n)) : EA R (n + n)) =
      ExteriorAlgebra.ιMulti R (n + n) e := by
    rw [coe_basis_ιMulti, emb_top]; rfl
  rw [← Submodule.coe_smul, ← map_top, coe_map, hv, ExteriorAlgebra.map_apply_ιMulti]
  have ha : (Matrix.toLin' (split (R := R) n)) ∘ e =
      Fin.append (e ∘ Fin.natAdd n) (e ∘ Fin.castAdd n) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Function.comp_apply, toLin_split, pairing_castAdd, Fin.append_left]; rfl
    · rw [Function.comp_apply, toLin_split, pairing_natAdd, Fin.append_right]; rfl
  rw [ha, ← ExteriorAlgebra.ιMulti_mul_ιMulti, ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm,
    ExteriorAlgebra.ιMulti_mul_ιMulti]
  have hb : Fin.append (e ∘ Fin.castAdd n) (e ∘ Fin.natAdd n) = e := Fin.append_castAdd_natAdd
  rw [hb, eps, Units.smul_def, Int.cast_smul_eq_zsmul]

theorem split_transpose : (split (R := R) n).transpose = split n := by
  rw [Matrix.transpose_permMatrix, Equiv.Perm.inv_def, pairing_self_inv]

/-- P38: the star is an involution in every size. -/
theorem star_sq :
    (compound n (split (R := R) n) * H (R := R) n n) *
      (compound n (split (R := R) n) * H (R := R) n n) = 1 := by
  set g := compound n (split (R := R) n)
  set Hm := H (R := R) n n
  set ε := eps (R := R) n
  have hL : g * Hm * g = ε • Hm := by
    have := laplace (R := R) n n (split n)
    rwa [← compound_transpose, split_transpose, det_split] at this
  have t : Hm = ε • Hm.transpose := by
    rw [H_transpose, smul_smul, eps_sq, one_smul]
  have hH : Hm * Hm = ε • 1 := by
    calc Hm * Hm = Hm * (ε • Hm.transpose) := by rw [← t]
      _ = ε • 1 := by rw [Matrix.mul_smul, H_mul_transpose]
  calc g * Hm * (g * Hm) = (g * Hm * g) * Hm := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hL, Matrix.smul_mul, hH, smul_smul, eps_sq, one_smul]

end MovingFrames.Compound

open MovingFrames.Compound
#print axioms H_mul_transpose
#print axioms H_transpose
#print axioms det_split
#print axioms star_sq
