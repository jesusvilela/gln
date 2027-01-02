# Pre-registration · phase 165: cubes at 3 against cubes at 7 and 13 (prediction)

Written 2027-01-02 at 00e435b8d. Dalla Torre (thesis, Leiden 2019, Thm 8.23,
§8.5, read in full text) and the classical Scholz/Washington argument make the
rank jump a local condition at 3. Checked here: for all 6,752 d ≤ 10⁵ with
3 ∤ h(d), the jump occurs exactly when ε⁸ ≡ 1 mod 9, i.e. ε is a 3-adic cube.
So the §159–§160 effect reads as a correlation between ε being a cube at 2
(the Eisenstein condition: ε mod 2 lies in 𝔽₄*, of order 3) and at 3. The
question is whether this is special to 3.

[eisenstein_cube.c](eisenstein_cube.c) reduces ε mod 4·9·7·13 along the
continued fraction. It matches every Eisenstein bit and the rank-jump
criterion on d ≤ 10⁵. Range: squarefree d ≡ 5 mod 8, 2·10⁸ < d ≤ 3·10⁸,
never computed here. For each ℓ, d with ℓ | d are excluded.

* **P278:** the Eisenstein share is lower when ε is a 3-adic cube, by more
  than 3 SE.
* **P279 (tame control):** being a cube at 7 changes the share by less than
  2 SE, and the same at 13.
* **Kill, for "special to 3":** either tame prime moves the share by more
  than 3 SE.

## Outcome (recorded after the run)

* **P278 held:** −0.0081 (−22.41 SE).
* **P279 failed; kill fired:** ℓ = 7 −16.68 SE, ℓ = 13 −14.69 SE.
* Design flaw: for inert ℓ ≡ 1 mod 3, norm-±1 units are automatically
  cubes. The exploratory split by (d/ℓ) is in README §165.
