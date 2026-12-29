import Init

/-! Composition of the coset coordinates used by Challenge.lean:23472.
Only multiplication and the laws explicitly listed below are needed. -/
namespace MovingFrames.Tower
variable {G H K X Y V : Type} [Mul G] [Mul H]

/-- At each outer coset x, record the new coset and the residual H step. -/
structure Chart (G H X : Type) [Mul G] where
  embed : H → G
  rep : X → G
  move : G → X → X
  step : G → X → H
  factor : ∀ g x, g * rep x = rep (move g x) * embed (step g x)

/-- A pair of successive representatives gives a single representative.
The inner index must move by the residual step, not by g. -/
def nest (a : Chart G H X) (b : Chart H K Y)
    (assoc : ∀ x y z : G, (x*y)*z = x*(y*z))
    (mul : ∀ h k, a.embed (h*k) = a.embed h * a.embed k) :
    Chart G K (X × Y) where
  embed := a.embed ∘ b.embed
  rep p := a.rep p.1 * a.embed (b.rep p.2)
  move g p := (a.move g p.1, b.move (a.step g p.1) p.2)
  step g p := b.step (a.step g p.1) p.2
  factor g p := by
    simp only [Function.comp_apply]
    rw [← assoc, a.factor, assoc, ← mul, b.factor, mul, ← assoc]

/-- Uniqueness of representative and residual makes independently chosen
direct transition data agree whenever the representative systems agree. -/
theorem unique_step (c d : Chart G K X)
    (same : d.rep = c.rep) (inc : d.embed = c.embed)
    (uniq : ∀ x y u v, c.rep x * c.embed u = c.rep y * c.embed v → x = y ∧ u = v)
    (g : G) (x : X) :
    c.move g x = d.move g x ∧ c.step g x = d.step g x := by
  apply uniq
  have h := d.factor g x
  rw [same, inc] at h
  exact (c.factor g x).symm.trans h

/-- A second group step acts on the already moved coset. -/
theorem cocycle (a : Chart G H X)
    (assoc : ∀ x y z : G, (x*y)*z = x*(y*z))
    (mul : ∀ h k, a.embed (h*k) = a.embed h * a.embed k)
    (uniq : ∀ x y u v, a.rep x * a.embed u = a.rep y * a.embed v → x = y ∧ u = v)
    (g h : G) (x : X) :
    a.move (g*h) x = a.move g (a.move h x) ∧
    a.step (g*h) x = a.step g (a.move h x) * a.step h x := by
  apply uniq
  rw [← a.factor, assoc, a.factor h, ← assoc, a.factor, assoc, mul]

/-- Transport of a labelled input block. -/
def send (a : Chart G H X) (act : H → V → V) (g : G) (p : X × V) : X × V :=
  (a.move g p.1, act (a.step g p.1) p.2)

theorem induction_tower (a : Chart G H X) (b : Chart H K Y)
    (assoc : ∀ x y z : G, (x*y)*z = x*(y*z))
    (mul : ∀ h k, a.embed (h*k) = a.embed h * a.embed k)
    (act : K → V → V) (g : G) (x : X) (y : Y) (v : V) :
    send (nest a b assoc mul) act g ((x,y),v) =
      let q := send a (send b act) g (x,y,v)
      ((q.1,q.2.1),q.2.2) := rfl

omit [Mul G] [Mul H] in
/-- Restricting the acting elements can uncover new fixed endpoints.
Keep the history predicate arbitrary, so every depth can be used. -/
def visible (P : V → Prop) (act : G → V → V) (x : V) : Prop :=
  P x ∧ ∀ g, act g x = x

omit [Mul G] [Mul H] in
theorem restrict_tower (P : V → Prop) (act : G → V → V)
    (i : H → G) (j : K → H) (x : V) :
    (visible P act x → visible P (act ∘ i) x) ∧
    (visible P (act ∘ i) x → visible P (act ∘ (i ∘ j)) x) :=
  ⟨fun h => ⟨h.1, fun t => h.2 (i t)⟩, fun h => ⟨h.1, fun t => h.2 (j t)⟩⟩

#print axioms nest
#print axioms unique_step
#print axioms cocycle
#print axioms induction_tower
#print axioms restrict_tower
end MovingFrames.Tower
