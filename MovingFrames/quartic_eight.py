"""Phase 101: for p = eps mod 8, z = g/conj g is a fourth power in its cyclic
group of order 4B (z^B = 1 in Z[i]/p) iff eps*p is a fourth power mod l.
Pure Python. Usage: quartic_eight.py N"""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1000000
sv = bytearray([1]) * (N + 1); sv[0] = sv[1] = 0
for i in range(2, int(N ** .5) + 1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
def mul(x, y, m): u, v = x; c, d = y; return ((u*c - v*d) % m, (u*d + v*c) % m)
def pw(x, n, m):
    r = (1, 0)
    while n:
        if n & 1: r = mul(r, x, m)
        x = mul(x, x, m); n >>= 1
    return r
tot = bad = 0; byclass = {}
for (a, b) in [(2,1),(2,3),(1,4),(2,5),(1,6),(4,5),(2,7),(5,6),(3,8),(5,8),(4,9),(1,10)]:
    l = a*a + b*b; q4 = {pow(x, 4, l) for x in range(1, l)}
    for p in range(7, N + 1):
        if not sv[p] or p == l or p % 8 not in (1, 7): continue
        eps = 1 if p % 8 == 1 else -1
        B = (p - eps) // 4
        four = pw((a, b), B, p) == pw((a, -b % p), B, p)
        pred = (eps * p) % l in q4
        tot += 1; bad += four != pred
        k = p % 16; byclass.setdefault(k, [0, 0]); byclass[k][0] += 1; byclass[k][1] += four != pred
print(f'{tot} cases over twelve l; exceptions: {bad}; by p mod 16: {byclass}')
print('law holds' if bad == 0 else 'KILL')
