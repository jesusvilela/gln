"""Phase 185: estimator check. Replace every Eisenstein bit in a 4-column file (d ebit omega L) by a draw with
P(E) = 1/3 - A exp(beta L) d^(-1/6) (seeded), so the true exponent is known; write the synthetic file.
Usage: eisenstein_sim.py IN OUT A BETA SEED"""
import sys, math, random
src, dst, A, B, seed = sys.argv[1], sys.argv[2], float(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
rng = random.Random(seed)
with open(dst, 'w') as g:
    for line in open(src):
        d, e, w, L = line.split(); p = 1/3 - A*math.exp(B*float(L))*int(d)**(-1/6)
        g.write(f'{d} {int(rng.random() < p)} {w} {L}\n')
