# Pre-registration · phase 159: the real field's own 3-torsion (prediction)

Written 2027-01-02 at 84368d7d0. So far 3-torsion entered only through
v₃(h(−3d)), a proxy by Scholz reflection. [real_classno.c](real_classno.c)
computes the narrow class number h⁺(d) of Q(√d) by counting cycles of
reduced indefinite forms; v₃(h⁺) = v₃(h). It matches the analytic class
number formula on all 305 d ≤ 3000. A timing run on two short windows near
10⁶ and 4·10⁶ counted how many d have 3 | h⁺ but was not joined with
Eisenstein bits. A run on d ≤ 10⁵ checked only the join and Scholz (below).

Range: squarefree d ≡ 5 mod 8, 3 ∤ d, 10⁶ < d ≤ 5·10⁶. The Eisenstein bits
and h(−3d) here were seen in §153–§155. The variable [3 | h(d)] has not
been joined with them. [eisenstein_real3.py](eisenstein_real3.py) fits
c = α + β(ω − 1) + γ_I·min(v₃(h(−3d)), 2) + γ_R·[3 | h(d)].

* **P268 (proxy suffices):** |γ_R| < 2·SE(γ_R).
* **P269:** γ_I stays positive by more than 3 SE with γ_R in the model.
* **P270 (Scholz, a check):** no d has 3 | h(d) with 3 ∤ h(−3d).

## Outcome (recorded after the run)

* **P270 held** (0 violations). **P269 held** (γ_I = 0.1471 ± 0.0150).
* **P268 failed:** γ_R = −0.0978 ± 0.0320.
* Deviation: real_classno.c does not skip d divisible by 3, and the join
  drops them. All 303,965 d with 3 ∤ d were matched.
