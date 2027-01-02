# Pre-registration · phase 117: the unit-order table modulo the quartic bit (proof)

Written 2027-01-02 at 69bd585e8, before any Lean is written. §116 proved
the non-square row. The other deterministic rows of §103 depend on the
fourth-power bit, which needs quartic reciprocity. So prove them with that
bit as a hypothesis. For z in any monoid with zⁿ = 1, n = 4B:

* **P191 (i):** B odd, z^{2B} = 1, z^B ≠ 1 ⇒ gcd(orderOf z, 4) = 2.
* **P191 (ii):** B even, z^{2B} = 1, z^B ≠ 1 ⇒ gcd(orderOf z, 4) = 4.
* **P191 (iii):** B odd, z^B = 1 ⇒ gcd(orderOf z, 4) = 1.

With §106, §115 and §116, the whole deterministic part of the §103 rule
is then a theorem, except that "z is a fourth power" enters as a
hypothesis; the quartic law of §101–§102 would supply it.
Budget: at most 6 failed compiles.

Kill: budget exhausted.

## Outcome (recorded after the proof)

* **P191 held:** (i) `gcd_two_of_square`, (ii) `gcd_four_of_square_even`,
  (iii) `gcd_one_of_fourth`, all with the standard axioms.
* 2 failed compiles, within the budget of 6.
