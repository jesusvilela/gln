import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! The sheaf of dependent functions on a discrete fibre. A chart may cover
only part of the fibre. Its frame renumbers places independently of other charts. -/
namespace MovingFrames.Split
variable {ι C : Type*}

structure Atlas (C ι : Type*) where
  patch : C → Set ι
  frame : C → ι ≃ ι
  cover : ∀ i, ∃ c, i ∈ patch c

namespace Atlas
variable (A : Atlas C ι)

def change (c d : C) := (A.frame c).trans (A.frame d).symm

theorem cocycle (c d e : C) (i : ι) :
    A.change d e (A.change c d i) = A.change c e i := by simp [change]

/-- Compatibility is compared in the actual residue fibre, using chart coordinates. -/
theorem glue {V : ι → Type*}
    (s : ∀ c i, A.frame c i ∈ A.patch c → V (A.frame c i))
    (agree : ∀ i c d (hc : i ∈ A.patch c) (hd : i ∈ A.patch d),
      (A.frame c).apply_symm_apply i ▸ s c ((A.frame c).symm i) (by simpa using hc) =
      ((A.frame d).apply_symm_apply i ▸ s d ((A.frame d).symm i) (by simpa using hd) : V i)) :
    ∃! f : ∀ i, V i, ∀ i c (hc : i ∈ A.patch c),
      f i = ((A.frame c).apply_symm_apply i ▸ s c ((A.frame c).symm i) (by simpa using hc) : V i) := by
  choose pick hp using A.cover
  refine ⟨fun i => (A.frame (pick i)).apply_symm_apply i ▸
    s (pick i) ((A.frame (pick i)).symm i) (by simpa using hp i), ?_, ?_⟩
  · intro i c hc
    exact agree i (pick i) c (hp i) hc
  · intro g hg
    funext i
    exact hg i (pick i) (hp i)
end Atlas

variable {R : Type*} [CommRing R] (P : ι → Ideal R)

/-- An integral lift of the delta section. Only its residues matter. -/
def Selects (v : ι) (a : R) : Prop :=
  ∀ w, a ∉ P w ↔ w = v

theorem selector [Finite ι] (maxi : ∀ i, (P i).IsMaximal)
    (inj : Function.Injective P) (v : ι) : ∃ a, Selects P v a := by
  classical
  have cop : Pairwise (Function.onFun IsCoprime P) := by
    intro i j h
    let _ := maxi i
    let _ := maxi j
    exact Ideal.isCoprime_of_isMaximal (inj.ne h)
  obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective cop
    (fun w => if w = v then 1 else 0)
  refine ⟨a, fun w => ?_⟩
  let _ := maxi w
  rw [← Ideal.Quotient.eq_zero_iff_mem, ha]
  by_cases h : w = v <;> simp [h]

end MovingFrames.Split
