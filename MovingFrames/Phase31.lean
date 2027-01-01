import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Phase 31. Cauchy–Binet in every size, from functoriality of exterior
powers. The compound C_n(X) is the matrix of ⋀ⁿ X in the basis of ⋀ⁿ R^m
indexed by n-element subsets. Its entries are the n×n minors. -/

namespace MovingFrames.Compound
open Module Set

variable {R : Type*} [CommRing R] {m : ℕ} (n : ℕ)

/-- The increasing enumeration of an n-element subset. -/
noncomputable def emb (s : powersetCard (Fin m) n) : Fin n → Fin m :=
  fun j => powersetCard.ofFinEmbEquiv.symm s j

/-- The basis of ⋀ⁿ R^m induced by the standard basis. -/
noncomputable def basis : Basis (powersetCard (Fin m) n) R (⋀[R]^n (Fin m → R)) :=
  (Pi.basisFun R (Fin m)).exteriorPower n

/-- The n-th compound matrix. -/
noncomputable def compound (X : Matrix (Fin m) (Fin m) R) :
    Matrix (powersetCard (Fin m) n) (powersetCard (Fin m) n) R :=
  LinearMap.toMatrix (basis n) (basis n) (exteriorPower.map n (Matrix.toLin' X))

/-- Functoriality: the compound of a product is the product of compounds. -/
theorem compound_mul (A B : Matrix (Fin m) (Fin m) R) :
    compound n (A * B) = compound n A * compound n B := by
  unfold compound
  rw [Matrix.toLin'_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp (basis n) (basis n) (basis n)]

theorem compound_one : compound n (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  unfold compound
  rw [Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

/-- The entries of the compound are the minors. -/
theorem compound_apply (X : Matrix (Fin m) (Fin m) R) (s t : powersetCard (Fin m) n) :
    compound n X s t = (X.submatrix (emb n s) (emb n t)).det := by
  unfold compound
  rw [LinearMap.toMatrix_apply, ← Basis.coord_apply, basis, exteriorPower.basis_coord,
    exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family]
  simp only [exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [emb, Matrix.toLin'_apply, Pi.basisFun_apply,
    Matrix.submatrix_apply, powersetCard.ofFinEmbEquiv_symm_apply]

/-- The Cauchy–Binet formula for n×n minors of a product of m×m matrices. -/
theorem cauchy_binet (A B : Matrix (Fin m) (Fin m) R) (s t : powersetCard (Fin m) n) :
    ((A * B).submatrix (emb n s) (emb n t)).det =
      ∑ u : powersetCard (Fin m) n,
        (A.submatrix (emb n s) (emb n u)).det * (B.submatrix (emb n u) (emb n t)).det := by
  rw [← compound_apply, compound_mul, Matrix.mul_apply]
  simp only [compound_apply]

end MovingFrames.Compound

open MovingFrames.Compound
#print axioms compound_mul
#print axioms compound_apply
#print axioms cauchy_binet
