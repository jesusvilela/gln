import Mathlib.NumberTheory.LSeries.Injectivity

namespace MovingFrames.Twists
variable {X : Type*}

/-- On a finite fibre, a different twist may distinguish each competitor.
Products let us remove one competitor at a time without losing earlier zeros. -/
theorem distinguish (T : Set (X → ℂ)) (one : 1 ∈ T)
    (mul : ∀ f ∈ T, ∀ g ∈ T, f*g ∈ T) (v : X) (s : Finset X)
    (sep : ∀ w ∈ s, ∃ f ∈ T, f v ≠ f w)
    (b : X → ℂ)
    (mom : ∀ f ∈ T, b v * f v + ∑ w ∈ s, b w * f w = 0) : b v = 0 := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simpa using mom 1 one
  | @insert w s hw ih =>
    obtain ⟨g,hg,ne⟩ := sep w (Finset.mem_insert_self ..)
    let c := fun x => b x * (g x - g w)
    have h : c v = 0 := by
      apply ih (fun x hx => sep x (Finset.mem_insert_of_mem hx))
      intro f hf
      have a := mom (g*f) (mul g hg f hf)
      have d := mom f hf
      have step (x : X) : c x * f x = b x * (g*f) x - g w * (b x * f x) := by
        simp only [c, Pi.mul_apply]
        ring
      have z : c v * f v + ∑ x ∈ insert w s, c x * f x = 0 := by
        simp only [step, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [show ∀ u r t q : ℂ, u - g w * r + (t - g w * q) =
          (u+t) - g w * (r+q) from fun _ _ _ _ => by ring, a, d]
        simp
      rw [Finset.sum_insert hw] at z
      simpa [show c w = 0 by simp [c]] using z
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ne)

theorem read_one (T : Set (X → ℂ)) (one : 1 ∈ T)
    (mul : ∀ f ∈ T, ∀ g ∈ T, f*g ∈ T) (v : X) (s : Finset X) (hv : v ∈ s)
    (sep : ∀ w ∈ s, w ≠ v → ∃ f ∈ T, f v ≠ f w)
    (a b : X → ℂ)
    (mom : ∀ f ∈ T, ∑ w ∈ s, a w * f w = ∑ w ∈ s, b w * f w) : a v = b v := by
  classical
  apply sub_eq_zero.mp
  apply distinguish T one mul v (s.erase v)
    (fun w h => sep w (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1) (fun x => a x - b x)
  intro f hf
  rw [Finset.add_sum_erase _ (fun x => (a x - b x) * f x) hv]
  simp only [sub_mul, Finset.sum_sub_distrib, mom f hf, sub_self]

end MovingFrames.Twists
