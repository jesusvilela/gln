# Pre-registration · phase 176: forced cubes in Lean (proof)

Written 2027-01-02 at b70b3e3c7. §165–§166 use the fact that a cube condition
is forced (uninformative) when the relevant unit group has order prime to 3.
Statements for [Phase176.lean](Phase176.lean):

* `cube_of_coprime`: in a finite group G with Nat.Coprime (Nat.card G) 3,
  every g equals h³ for some h.
* `zmod_unit_cube`: for a prime p with p % 3 = 2, every unit of ZMod p is a cube.

Budget: 3 failed compiles. Kill: not axiom-clean (beyond propext,
Classical.choice, Quot.sound) within budget.

## Outcome (recorded after the run)

* Both theorems are proved, with axioms propext, Classical.choice, Quot.sound.
* 1 failed compile: the coprimality argument of `powCoprime` was the wrong
  way round.
