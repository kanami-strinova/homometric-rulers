"""Exact finite checks of the MA(1) Green and three-lag tent estimates.

Python 3 standard library only. The evaluation point is r_1=-1/2 and
the local model fits every autocovariance, including the variance.
Rectangle calculations use integers after clearing denominators.
The full Fisher calculation uses rational matrix inverses.
"""

from fractions import Fraction as Q
from itertools import combinations


def inverse(A):
    """Gauss-Jordan inverse of a positive definite matrix."""
    n = len(A)
    rows = [list(map(Q, row)) + [Q(i == j) for j in range(n)]
            for i, row in enumerate(A)]
    for j in range(n):
        pivot = rows[j][j]
        assert pivot > 0
        rows[j] = [x/pivot for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [x-row[j]*y for x, y in zip(row, rows[j])]
    return [row[n:] for row in rows]


def covariance(S):
    return [[Q(x == y)-Q(abs(x-y) == 1, 2) for y in S] for x in S]


def green(n):
    """Return (n+1) times the precision on a length-n run."""
    return [[2*((n+1)*min(i, j)-i*j) for j in range(1, n+1)]
            for i in range(1, n+1)]


def check_green():
    count = 0
    for n in range(1, 13):
        K = green(n)
        assert inverse(covariance(range(n))) == [
            [Q(x, n+1) for x in row] for row in K]

        def entry(i, j):
            return K[i][j] if 0 <= i < n and 0 <= j < n else 0

        # Outside an interval the corresponding coordinate vector is zero.
        for i, j in combinations(range(-3, n+3), 2):
            norm = entry(i, i)+entry(j, j)-2*entry(i, j)
            assert 0 <= norm <= 2*(j-i)*(n+1)
            if 0 <= i < j < n:
                assert norm == 2*(j-i)*(n+1-(j-i))
            count += 1
    print("Green inverses verified for run lengths 1..12")
    print("Unit-vector differences, including outside indices:", count)


def check_rectangles():
    empty = small = large = clipped = 0
    for r in range(1, 8):
        for s in range(1, 8):
            U, V = green(r), green(s)
            # Offsets outside [1-r,s-1] give empty diagonals. They test
            # clipping on either side, including empty middle diagonals.
            for g, h, j in combinations(range(-r-1, s+2), 3):
                span = j-g
                b = {g: h-j, h: span, j: g-h}
                # Z is span times the tent, on the extended rectangle.
                def tent(t):
                    return max(0, min((j-h)*(t-g), (h-g)*(j-t)))

                Z = [[tent(y-x) for y in range(s+1)] for x in range(r+1)]
                entries = []
                for x in range(r):
                    for y in range(s):
                        diff = Z[x][y]+Z[x+1][y+1]-Z[x+1][y]-Z[x][y+1]
                        assert diff == b.get(y-x, 0)
                        if diff:
                            entries.append((x, y, diff))
                m = len(entries)
                if not m:
                    empty += 1
                    continue
                if g < 1-r or j >= s:
                    clipped += 1
                norm = sum(a*c*U[x][u]*V[y][v]
                           for x, y, a in entries for u, v, c in entries)
                scale = (r+1)*(s+1)
                tent_norm = sum(a*a for row in Z for a in row)
                assert 0 <= norm <= 4*scale*tent_norm
                assert norm <= 4*m**3*span**3*scale
                assert norm <= 12*m*span**5*scale
                if m <= span:
                    small += 1
                else:
                    large += 1
                    assert tent_norm <= 3*m*span**5
    assert min(empty, small, large, clipped) > 0
    print("All ordered rectangle sizes 1..7 by 1..7")
    print("Empty stencils:", empty, "nonempty clipped stencils:", clipped)
    print("Both bounds verified for m <= span:", small, "m > span:", large)


def check_fisher():
    rulers = tests = 0
    for d in range(4, 10):
        for mask in range(1 << (d-2)):
            S = [0]+[i+1 for i in range(d-2) if mask >> i & 1]+[d-1]
            groups = [[(i, j) for i, x in enumerate(S)
                       for j, y in enumerate(S) if abs(y-x) == h]
                      for h in range(d)]
            if not all(groups):
                continue
            rulers += 1
            K = inverse(covariance(S))
            # Gaussian trace formula, independent of the tent construction.
            I = [[sum(K[i][u]*K[j][v] for i, j in A for u, v in B)/2
                  for B in groups] for A in groups]
            C = inverse(I)
            for g, h, j in combinations(range(1, d), 3):
                span = j-g
                M = max(len(groups[t])//2 for t in (g, h, j))
                b = {g: h-j, h: span, j: g-h}
                info = sum(b[t]*b[u]*I[t][u] for t in b for u in b)/span**2
                assert 0 < info <= min(216*M**3*span, 72*M*span**3)
                assert C[h][h]*info >= 1
                tests += 1
    print("Complete rulers of dimensions 4..9:", rulers)
    print("Three-positive-lag information and inverse tests:", tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_green()
    check_rectangles()
    check_fisher()
