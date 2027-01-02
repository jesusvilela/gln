# Pre-registration · phase 95: the split quartic reduction in Lean

Written 2027-01-02 at 6b1bf2101, before the proof.

* **P160:** for a prime p ≡ 1 mod 16, a prime π = a+bi with p = π·π̄
  (the data of `pi_setup`), and any g: a collision mod p at depth
  (p−1)/16 holds iff g^{(p−1)/4} ≡ ḡ^{(p−1)/4} mod π. This is the
  reciprocity-free half of the split case of QUARTIC_LAW.md.
  Route: `coll_iff_pow_four` in ℤ[i]/π, and `lift_pi_gen` with
  `conj_rel` to pass from π back to p.

Kill: extra hypotheses needed.

## Outcome (recorded after the run)

* **P160 held**; compiled on the first attempt. Standard axioms only.
