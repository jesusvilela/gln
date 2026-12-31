import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.FiniteAbelian.Duality

namespace MovingFrames.FiniteTests
open scoped nonZeroDivisors
variable {X G : Type*} [CommGroup G] (q : X → G)

def tests : Set (X → ℂ) :=
  Set.range fun χ : G →* ℂˣ => fun x => (χ (q x) : ℂ)

theorem trivial_mem : 1 ∈ tests q := ⟨1,rfl⟩

theorem closed (f : X → ℂ) (hf : f ∈ tests q) (g : X → ℂ) (hg : g ∈ tests q) :
    f*g ∈ tests q := by
  obtain ⟨χ,rfl⟩ := hf
  obtain ⟨ψ,rfl⟩ := hg
  exact ⟨χ*ψ,rfl⟩

theorem nonzero (f : X → ℂ) (hf : f ∈ tests q) (x : X) : f x ≠ 0 := by
  obtain ⟨χ,rfl⟩ := hf
  exact Units.ne_zero _

variable [Finite G]

theorem finite : (tests q).Finite := Set.finite_range _

theorem separates (x y : X) :
    (∃ f ∈ tests q, f x ≠ f y) ↔ q x ≠ q y := by
  constructor
  · rintro ⟨_,⟨χ,rfl⟩,hne⟩ e
    exact hne (congrArg (fun z => (χ z : ℂ)) e)
  · intro h
    obtain ⟨χ,hχ⟩ := not_forall.mp (mt
      (CommGroup.forall_apply_eq_apply_iff G (M := ℂ)).mp h)
    exact ⟨_,⟨χ,rfl⟩, fun e => hχ (Units.ext e)⟩

omit [Finite G] in
/-- A fixed finite quotient must lose the distinction at its exponent. -/
theorem collision (x y : G) (χ : G →* ℂˣ) :
    χ (x ^ Monoid.exponent G) = χ (y ^ Monoid.exponent G) := by
  rw [Monoid.pow_exponent_eq_one, Monoid.pow_exponent_eq_one]

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

open Classical in
/-- The extension at the zero ideal is a placeholder for total functions.
Positive norm fibres never evaluate it. -/
noncomputable def idealClass (I : Ideal R) : ClassGroup R :=
  if h : I ∈ (Ideal R)⁰ then ClassGroup.mk0 ⟨I,h⟩ else 1

theorem class_on_nonzero (I : (Ideal R)⁰) : idealClass I.val = ClassGroup.mk0 I := by
  simp [idealClass, I.property]

theorem principal (I : (Ideal R)⁰) (h : Submodule.IsPrincipal I.val)
    (χ : ClassGroup R →* ℂˣ) : χ (idealClass I.val) = 1 := by
  rw [class_on_nonzero, (ClassGroup.mk0_eq_one_iff I.property).mpr h, map_one]

theorem class_collision (I J : (Ideal R)⁰)
    (χ : ClassGroup R →* ℂˣ) :
    χ (idealClass (I ^ Monoid.exponent (ClassGroup R)).val) =
    χ (idealClass (J ^ Monoid.exponent (ClassGroup R)).val) := by
  simp only [class_on_nonzero, map_pow, Monoid.pow_exponent_eq_one, map_one]

end MovingFrames.FiniteTests
