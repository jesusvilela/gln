import MovingFrames.Phase31
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Phase 33. The Laplace identity in every size. On R^(n+k) the wedge
product ⋀ⁿ × ⋀ᵏ → ⋀ⁿ⁺ᵏ ≅ R is given in the subset bases by the sign
matrix H, and ⋀ⁿ⁺ᵏ X is multiplication by det X. Hence
(C_n X)ᵀ H C_k X = det X · H. -/

namespace MovingFrames.Compound
open Module Set

variable {R : Type*} [CommRing R]

variable (R) in
/-- The exterior algebra of R^m. -/
abbrev EA (m : ℕ) := ExteriorAlgebra R (Fin m → R)

/-- The full subset. -/
def top (m : ℕ) : powersetCard (Fin m) m :=
  ⟨Finset.univ, by rw [powersetCard.mem_iff]; simp⟩

theorem top_unique {m : ℕ} (u : powersetCard (Fin m) m) : u = top m :=
  Subtype.ext (Finset.eq_univ_of_card _ (by rw [powersetCard.card_eq, Fintype.card_fin]))

theorem emb_top (m : ℕ) : emb m (top m) = id := by
  have h := Finset.orderEmbOfFin_unique' (s := (Finset.univ : Finset (Fin m))) (k := m)
    (by simp) (f := (OrderIso.refl (Fin m)).toOrderEmbedding) (fun x => Finset.mem_univ _)
  funext j
  unfold emb
  rw [powersetCard.ofFinEmbEquiv_symm_apply]
  show Finset.orderEmbOfFin Finset.univ _ j = j
  rw [← h]
  rfl

theorem compound_top {m : ℕ} (X : Matrix (Fin m) (Fin m) R) :
    compound m X (top m) (top m) = X.det := by
  rw [compound_apply, emb_top, Matrix.submatrix_id_id]

theorem toLin_compound {m : ℕ} (n : ℕ) (X : Matrix (Fin m) (Fin m) R) :
    Matrix.toLin (basis n) (basis n) (compound n X) = exteriorPower.map n (Matrix.toLin' X) := by
  unfold compound
  exact Matrix.toLin_toMatrix _ _ _

theorem map_basis {m : ℕ} (n : ℕ) (X : Matrix (Fin m) (Fin m) R) (s : powersetCard (Fin m) n) :
    exteriorPower.map n (Matrix.toLin' X) (basis n s) = ∑ u, compound n X u s • basis n u := by
  rw [← toLin_compound, Matrix.toLin_self]

theorem map_top {m : ℕ} (X : Matrix (Fin m) (Fin m) R) :
    exteriorPower.map m (Matrix.toLin' X) (basis m (top m)) = X.det • basis m (top m) := by
  rw [map_basis, Fintype.sum_eq_single (top m) (fun u hu => absurd (top_unique u) hu),
    compound_top]

theorem coe_basis {m : ℕ} (n : ℕ) (s : powersetCard (Fin m) n) :
    (basis (R := R) n s : EA R m) = ExteriorAlgebra.ιMulti_family R n (Pi.basisFun R (Fin m)) s := by
  rw [basis, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe]

/-- The restriction of the exterior algebra map is the exterior power map. -/
theorem coe_map {m : ℕ} (n : ℕ) (X : Matrix (Fin m) (Fin m) R) (x : ⋀[R]^n (Fin m → R)) :
    (exteriorPower.map n (Matrix.toLin' X) x : EA R m) =
      ExteriorAlgebra.map (Matrix.toLin' X) (x : EA R m) := by
  have : (Submodule.subtype _).comp (exteriorPower.map n (Matrix.toLin' X)) =
      (ExteriorAlgebra.map (Matrix.toLin' X)).toLinearMap.comp (Submodule.subtype _) := by
    refine (basis n).ext fun s => ?_
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
    rw [basis, exteriorPower.basis_apply]
    simp only [exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun this x

variable (n k : ℕ)

/-- The wedge pairing in the subset bases. -/
def H : Matrix (powersetCard (Fin (n + k)) n) (powersetCard (Fin (n + k)) k) R :=
  fun s t => if h : Disjoint s.val t.val then
    ((Equiv.Perm.sign (powersetCard.permOfDisjoint h) : ℤ) : R) else 0

theorem wedge (s : powersetCard (Fin (n + k)) n) (t : powersetCard (Fin (n + k)) k) :
    (basis (R := R) n s : EA R (n + k)) * (basis (R := R) k t : EA R (n + k)) =
      H (R := R) n k s t • (basis (R := R) (n + k) (top (n + k)) : EA R (n + k)) := by
  rw [coe_basis, coe_basis, coe_basis]
  unfold H
  split_ifs with h
  · rw [ExteriorAlgebra.ιMulti_family_mul_of_disjoint (R := R) (h := h),
      top_unique (powersetCard.disjUnion h), Units.smul_def, Int.cast_smul_eq_zsmul]
  · rw [ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint (R := R) (h := h), zero_smul]

/-- The Laplace identity. -/
theorem laplace (X : Matrix (Fin (n + k)) (Fin (n + k)) R) :
    (compound n X).transpose * H (R := R) n k * compound k X = X.det • H (R := R) n k := by
  ext s t
  set F := ExteriorAlgebra.map (Matrix.toLin' X)
  set v := basis (R := R) (n + k) (top (n + k))
  have lhs : F ((basis (R := R) n s : EA R (n + k)) * (basis (R := R) k t : EA R (n + k))) =
      ((H n k s t * X.det) • v : ⋀[R]^(n + k) (Fin (n + k) → R)) := by
    rw [wedge, map_smul, ← coe_map, map_top]
    simp only [Submodule.coe_smul, smul_smul, v]
  have rhs : F ((basis (R := R) n s : EA R (n + k)) * (basis (R := R) k t : EA R (n + k))) =
      ((∑ u, ∑ w, compound n X u s * H n k u w * compound k X w t) • v :
        ⋀[R]^(n + k) (Fin (n + k) → R)) := by
    rw [map_mul, ← coe_map, ← coe_map, map_basis, map_basis]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_mul, Finset.mul_sum,
      smul_mul_smul_comm, wedge, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    congr 1
    ring
  have e := Subtype.val_injective (lhs.symm.trans rhs)
  have c := congrArg ((basis (n + k)).coord (top (n + k))) e
  simp only [map_smul, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, v] at c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm, mul_comm, c]

section Star
variable {m : ℕ}

theorem compound_transpose (n : ℕ) (X : Matrix (Fin m) (Fin m) R) :
    compound n X.transpose = (compound n X).transpose := by
  ext s t
  rw [Matrix.transpose_apply, compound_apply, compound_apply, ← Matrix.transpose_submatrix,
    Matrix.det_transpose]

/-- Orthogonal maps for an involutive form have determinant ±1. -/
theorem det_sq {G X : Matrix (Fin m) (Fin m) R} (hG : G * G = 1)
    (h : X.transpose * G * X = G) : X.det * X.det = 1 := by
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e
  have u : G.det * G.det = 1 := by rw [← Matrix.det_mul, hG, Matrix.det_one]
  calc X.det * X.det = X.det * X.det * (G.det * G.det) := by rw [u, mul_one]
    _ = (X.det * G.det * X.det) * G.det := by ring
    _ = 1 := by rw [e, u]

/-- The star commutes with every orthogonal X up to the sign det X, in
every even dimension 2n, for any form with G G = 1. -/
theorem star_commute (n : ℕ) {G X : Matrix (Fin (n + n)) (Fin (n + n)) R} (hG : G * G = 1)
    (h : X.transpose * G * X = G) :
    compound n X * (compound n G * H n n) = X.det • ((compound n G * H n n) * compound n X) := by
  set c := compound n X
  set g := compound n G
  set d := X.det
  have hg : g * g = 1 := by rw [← compound_mul, hG, compound_one]
  have hc : c.transpose * g * c = g := by
    rw [← compound_transpose, ← compound_mul, ← compound_mul, h]
  have hL : c.transpose * H n n * c = d • H (R := R) n n := laplace n n X
  have hd : d * d = 1 := det_sq hG h
  have left : (g * c.transpose * g) * c = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc c.transpose, hc, hg]
  have right : c * (g * c.transpose * g) = 1 := mul_eq_one_comm.mp left
  have cgc : c * g * c.transpose = g := by
    calc c * g * c.transpose = c * g * c.transpose * (g * g) := by rw [hg, Matrix.mul_one]
      _ = (c * (g * c.transpose * g)) * g := by simp only [Matrix.mul_assoc]
      _ = g := by rw [right, Matrix.one_mul]
  have key : H n n * (g * c.transpose * g) = d • (c.transpose * H (R := R) n n) := by
    have e : c.transpose * H n n * c * (g * c.transpose * g) =
        d • H (R := R) n n * (g * c.transpose * g) := by rw [hL]
    rw [Matrix.mul_assoc (c.transpose * H n n), right, Matrix.mul_one, Matrix.smul_mul] at e
    rw [e, smul_smul, hd, one_smul]
  calc c * (g * H n n) = c * (g * H n n) * ((g * c.transpose * g) * c) := by
        rw [left, Matrix.mul_one]
    _ = c * g * (H n n * (g * c.transpose * g)) * c := by simp only [Matrix.mul_assoc]
    _ = d • (c * g * c.transpose * H n n * c) := by
        rw [key, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    _ = d • (g * H n n * c) := by rw [cgc]

/-- The coordinate pairing i ↔ i + n on Fin (n + n). -/
def pairing (n : ℕ) : Equiv.Perm (Fin (n + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

theorem pairing_sq (n : ℕ) : pairing n * pairing n = 1 := by
  ext i
  simp [pairing, Equiv.Perm.mul_apply]

/-- The split form of dimension 2n. -/
abbrev split (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) R := (pairing n).permMatrix R

theorem split_sq (n : ℕ) : split (R := R) n * split n = 1 := by
  rw [← Matrix.permMatrix_mul, pairing_sq, Matrix.permMatrix_one]

/-- P37: the Hodge star identity for the split form, for every n. -/
theorem star_split (n : ℕ) {X : Matrix (Fin (n + n)) (Fin (n + n)) R}
    (h : X.transpose * split n * X = split n) :
    compound n X * (compound n (split n) * H n n) =
      X.det • ((compound n (split n) * H n n) * compound n X) :=
  star_commute n (split_sq n) h

/-- The Phase 30 rank invariant r₊ is invariant under the special
orthogonal group of any form with G G = 1, in every dimension 2n. This
covers the split form and the block forms of `very_even_census.py`. -/
theorem rank_invariant (n : ℕ) {G X N : Matrix (Fin (n + n)) (Fin (n + n)) R}
    (hG : G * G = 1) (h : X.transpose * G * X = G) (hdet : X.det = 1) :
    Matrix.rank ((compound n (1 + X * N * X⁻¹) - 1) * (1 + compound n G * H n n)) =
      Matrix.rank ((compound n (1 + N) - 1) * (1 + compound n G * H n n)) := by
  set S := compound n G * H (R := R) n n
  have hu : IsUnit X.det := by rw [hdet]; exact isUnit_one
  have hx : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hu
  have hxi : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hu
  set c := compound n X
  set ci := compound n X⁻¹
  have cci : c * ci = 1 := by rw [← compound_mul, hx, compound_one]
  have cic : ci * c = 1 := by rw [← compound_mul, hxi, compound_one]
  have comm : c * S = S * c := by rw [star_commute n hG h, hdet, one_smul]
  have commi : ci * S = S * ci := by
    calc ci * S = ci * S * (c * ci) := by rw [cci, Matrix.mul_one]
      _ = ci * (c * S) * ci := by rw [comm]; simp only [Matrix.mul_assoc]
      _ = S * ci := by rw [← Matrix.mul_assoc ci c, cic, Matrix.one_mul]
  have conj : 1 + X * N * X⁻¹ = X * (1 + N) * X⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hx]
  have e : (compound n (1 + X * N * X⁻¹) - 1) * (1 + S) =
      c * ((compound n (1 + N) - 1) * (1 + S)) * ci := by
    rw [conj, compound_mul, compound_mul]
    have h1 : ci * (1 + S) = (1 + S) * ci := by
      rw [Matrix.mul_add, Matrix.add_mul, commi, Matrix.mul_one, Matrix.one_mul]
    calc (c * compound n (1 + N) * ci - 1) * (1 + S)
        = (c * compound n (1 + N) * ci - c * ci) * (1 + S) := by rw [cci]
      _ = c * (compound n (1 + N) - 1) * (ci * (1 + S)) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = c * ((compound n (1 + N) - 1) * (1 + S)) * ci := by
        rw [h1]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det ci _ (Matrix.isUnit_det_of_right_inverse cic),
    Matrix.rank_mul_eq_right_of_isUnit_det c _ (Matrix.isUnit_det_of_right_inverse cci)]

end Star

end MovingFrames.Compound

open MovingFrames.Compound
#print axioms laplace
#print axioms star_commute
#print axioms star_split
#print axioms rank_invariant
