# Pre-registration · phase 170: does the cube count explain the ω trend? (prediction)

Written 2027-01-02 at 5e7378c16. The ω effect (§150–§156) and the cube effect
(§165–§169) are both unexplained. A link is argued against: larger ω means
ℓ | d more often, which removes cube conditions rather than adding cubes.
[eisenstein_omega_k.py](eisenstein_omega_k.py) regresses the Eisenstein bit
on ω − 1, with and without K (the number of the ten primes where ε is a
cube). Amendment, made before the fresh run finished: a code smoke test on d ≤ 10⁵
(10,134 d), run just before this file was committed, printed ω −0.0152 ±
0.0054 alone and −0.0239 ± 0.0054 with K. So the sentence originally here,
"not analysed jointly on any data", was wrong. No fresh data had been seen. Fresh
range, full mode: 4·10⁸ < d ≤ 4.5·10⁸.

* **P290:** the ω coefficient is negative by more than 3 SE in both models.
* **P291 (independence):** adding K changes the ω coefficient by less than
  2 SE of the joint-model estimate.

## Outcome (recorded after the run)

* **P290 held:** −0.00166 ± 0.00020 and −0.00253 ± 0.00020.
* **P291 failed:** a shift of 0.00087 (4.3 SE), away from zero.
