"""Phase 183: split the eisenstein_ram.c rows (d ebit omega L) by whether 3 divides h(-3d) (eisenstein_h3b.c rows:
d ebit h(-3d) omega), joined on d, and write two 4-column files for eisenstein_ram.py.
Usage: eisenstein_ram3.py OUT0 OUT1 --L LFILES... --H HFILES..."""
import sys
out0, out1 = sys.argv[1], sys.argv[2]; a = sys.argv[3:]; iL, iH = a.index('--L'), a.index('--H')
H = {}
for f in a[iH+1:]:
    for line in open(f):
        d, e, h, w = line.split(); H[int(d)] = (int(e), int(h))
n = [0, 0]; bad = 0
with open(out0, 'w') as g0, open(out1, 'w') as g1:
    for f in a[iL+1:iH]:
        for line in open(f):
            t = line.split(); d = int(t[0])
            if d not in H: continue
            if H[d][0] != int(t[1]): bad += 1
            k = int(H[d][1] % 3 == 0); n[k] += 1; (g1 if k else g0).write(line)
print(f'3 does not divide h(-3d): {n[0]} d; 3 divides: {n[1]} d; Eisenstein-bit disagreements between kernels: {bad}')
