# Pre-registration · phase 173: 2-torsion beyond genus (prediction)

Written 2027-01-02 at 4f87f9d57. The narrow 2-rank of Q(√d) is ω − 1 (genus
theory; checked by an assertion in the script). So the ω trend is a 2-rank
trend. If "more class group ⇒ lower Eisenstein share" holds for 2 as for 3,
then extra 2-power at fixed ω (2^ω | h⁺, i.e. 4-rank > 0) should lower the
share. Data: the §163 real_classno output, 9·10⁶ < d ≤ 1.5·10⁷, with 3 ∤ d.
Its Eisenstein bits were seen in §163; h⁺ mod 2^ω has not been analysed
([eisenstein_two.py](eisenstein_two.py)).

* **P295:** the pooled effect at fixed ω (ω = 2..5) is negative by more than 2 SE.
* **Kill:** it is within 1 SE of 0, or positive.

## Outcome (recorded after the run)

* **Kill fired:** −0.0015 (−0.86 SE) pooled. The genus assertion held on every d.
* The script's empty-pool crash on a small file was fixed afterwards. The output is unchanged.
