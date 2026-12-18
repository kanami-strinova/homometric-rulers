"""Independent exact finite checks for the likelihood expansion and count algebra."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import prod, factorial


def cycles(pi):
    unused = set(range(len(pi)))
    sizes = []
    while unused:
        i, length = min(unused), 0
        while i in unused:
            unused.remove(i)
            length += 1
            i = pi[i]
        sizes.append(length)
    return tuple(sorted(sizes))


def kernel():
    # A=(a,b,c) denotes [[a,b],[b,c]]. The products need not commute.
    matrices = [((2, 1, -1), (1, -2, 1)), ((3, 0, 1), (0, -1, 2)),
                ((2, 1, 3), (2, 1, 3)), ((1, 1, 1), (-1, 0, 2)),
                ((0, 0, 0), (1, 2, 3))]
    polys = {k: Counter(cycles(p) for p in permutations(range(k))) for k in range(1, 8)}
    cases = 0
    for (a, b, c), (u, v, w) in matrices:
        # Both matrices divided by 8 have norm < 1.
        pair = ((a*u+b*v, a*v+b*w), (b*u+c*v, b*v+c*w))
        M = tuple(tuple(F(e, 64) for e in row) for row in pair)
        T = M[0][0] + M[1][1]
        D = M[0][0]*M[1][1] - M[0][1]*M[1][0]
        traces = [F(2)]
        Z = ((1, 0), (0, 1))
        for _ in range(7):
            Z = tuple(tuple(sum(Z[i][q]*M[q][j] for q in range(2))
                            for j in range(2)) for i in range(2))
            traces.append(Z[0][0]+Z[1][1])
        for n in (1, 2, 3, 5, 8, 11):
            p = F(n, 2)
            c0, c1 = F(0), F(1)
            for k, hist in polys.items():
                # From differentiating (1-Tt+Dt^2)^(-p).
                c0, c1 = c1, ((k-1+p)*T*c1 - (k-2+2*p)*D*c0)/k
                cyc = sum(count*p**len(lengths)*prod(traces[j] for j in lengths)
                          for lengths, count in hist.items()) / factorial(k)
                assert cyc == c1
                assert sum(count*p**len(l) for l,count in hist.items()) == prod(p+j for j in range(k))
                cases += 1
    print('Exact determinant and cycle-coefficient comparisons:', cases)


def count_algebra():
    checked = 0
    for d in range(2, 13):
        for mask in range(1 << (d-2)):
            obs = [0] + [j+1 for j in range(d-2) if mask >> j & 1] + [d-1]
            m = Counter(i-j for i in obs for j in obs if i >= j)
            if len(m) != d:
                continue
            W = sum(F(d-h, m[h]) for h in range(d))
            assert 0 < W <= d * (d+1) // 2
            for k in {len(obs), d}:
                for n in (1, d, d*d, d**4):
                    for r2 in (F(1), F(1, 7), F(1, d*d)):
                        lower = d * min(r2, F(d*d, n*k*k))
                        upper = min(d*r2, 18*W/n)
                        assert upper <= lower*18*max(1, F(k*k, d**3)*W)
                        checked += 1
    print('Exact algebra for the count-based comparison:', checked)


if __name__ == '__main__':
    kernel()
    count_algebra()
    print('Finite checks only. No minimax risk was evaluated.')
