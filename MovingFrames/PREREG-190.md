# Pre-registration · phase 190: why the unit index is 1 or 3, in Lean (proof)

Written 2027-01-02 at 9f9f2daa9. The whole thread (§139–§189) rests on
(O_K/2)* ≅ 𝔽₄* for d ≡ 5 mod 8. The fact used is that the cube of any
half-integer element (x+y√d)/2 with x, y odd lies in ℤ[√d]. So
[O*: ℤ[√d]*] divides 3. Statement for [Phase190.lean](Phase190.lean):

* `half_cube_integral`: x, y odd and d % 8 = 5 imply
  8 ∣ x³ + 3xy²d and 8 ∣ 3x²y + y³d.
* `half_sq_not_integral`: under the same hypotheses, the square is not
  integral: ¬ 4 ∣ x² + y²d. So the order of the class is exactly 3 and not 1
  or 2. (The factor 4 is right: the square is ((x²+dy²) + 2xy√d)/4.)

Budget: 3 failed compiles. Kill: not axiom-clean within budget.

## Outcome (recorded after the run)

* `half_sq_not_integral`: proved on the first compile.
* `half_cube_integral`: proved and axiom-clean, but only after 4 failed
  compiles against a budget of 3. **The kill fired by rule**, and the final
  proof is recorded as coming after the budget.
