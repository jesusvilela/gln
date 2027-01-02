"""Phase 60 control. For n <= 12 distinct partitions of n have distinct
kernel sequences sum min(m, part), and the multiplicity formula
count(m+1) = 2 k(m+1) - k(m) - k(m+2) holds. No external packages."""
def partitions(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for r in partitions(n - k, k): yield (k,) + r
total = 0
for n in range(13):
    P = list(partitions(n)); K = [tuple(sum(min(m, d) for d in p) for m in range(n + 3)) for p in P]
    assert len(set(K)) == len(P)
    assert all(p.count(m + 1) == 2 * k[m + 1] - k[m] - k[m + 2] for p, k in zip(P, K) for m in range(n + 1))
    total += len(P)
print(f'{total} partitions of n <= 12: kernel sequences are distinct and recover the multiplicities')
