"""Exact controls for two chains of length two, with no external packages."""
from itertools import product

# Coordinates are 00, 01, 10, 11. One step lowers either available index.
def step(z):
    _, b, c, d = z
    return (b+c, d, d, 0)

def require(condition):
    if not condition:
        raise ArithmeticError('tensor control failed')

zero = (0, 0, 0, 0)
top = (0, 0, 0, 1)
bottom = (1, 0, 0, 0)
cross = (0, 1, -1, 0)
require(step(step(top)) == (2, 0, 0, 0))
require(step(step(step(top))) == zero)
require(step(cross) == zero and cross[1] != cross[2])
# In characteristic two enumerate the entire space, not just pure tensors.
vectors = list(product(range(2), repeat=4))
image2 = {tuple(x % 2 for x in step(step(v))) for v in vectors}
require(image2 == {zero} and bottom not in image2)
print('Two chains: multiplicity 2, extra kernel direction, zero square over F₂.')
