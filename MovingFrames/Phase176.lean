import Mathlib

/-!
# Phase 176 · forced cubes

In a finite group of order prime to 3 every element is a cube; in particular every unit of `ZMod p`
is a cube when `p ≡ 2 mod 3`. This is the "forced cube" fact behind §165–§166.
-/

namespace MovingFrames

theorem cube_of_coprime {G : Type*} [Group G] [Finite G] (h : Nat.Coprime (Nat.card G) 3) (g : G) :
    ∃ x : G, x ^ 3 = g := by
  obtain ⟨x, hx⟩ := (powCoprime h).surjective g
  exact ⟨x, hx⟩

theorem zmod_unit_cube (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) (u : (ZMod p)ˣ) :
    ∃ x : (ZMod p)ˣ, x ^ 3 = u := by
  apply cube_of_coprime _ u
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out)]
  have h2 : (p - 1) % 3 = 1 := by have := Fact.out (p := p.Prime); have := this.two_le; omega
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega

end MovingFrames

#print axioms MovingFrames.cube_of_coprime
#print axioms MovingFrames.zmod_unit_cube
