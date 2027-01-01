# Pre-registration · phase 66: the collision depth is a group order

Written 2027-01-01 at 59e45e63a, before the proof.

Let ρ = label(2+i) / label(2−i) in the ray group mod M (M prime to 5).

* **P112:** the labels of (2+i)^j and (2−i)^j agree iff orderOf ρ ∣ j.
  So the collision depths are exactly the multiples of r(M) = orderOf ρ.
* **P113:** consequences. (a) If 4·5^B < M², then B < orderOf ρ
  (the §21 bound restated). (b) For p ≡ 3 mod 4 prime,
  orderOf ρ ∣ (p+1)/4 (§65's inequality upgraded to the divisibility the
  data showed). (c) 0 < orderOf ρ for M ≠ 0 (the ray group is finite).

Control: `order_control.py` checks, for M ≤ 600 prime to 5 and
j ≤ 3·r(M), that collision at depth j happens iff r(M) | j, with r(M)
from direct iteration. Kill: any j where it fails.

Scope: restates depths as an order; gives no new estimate of the order.
