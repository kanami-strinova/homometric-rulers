"""Exact comparison of three Gaussian risk criteria for six-mark rulers.

Run with Python 3 and the standard library. MA(1) is the evaluation point.
The Fisher information treats all autocovariances as free local parameters,
except for lag zero in the known-variance calculation. BLUE here means the
best unbiased linear combination of products *within each lag*. Joint GLS
can also use contrasts across other lags, and equals the inverse information.

The 53 rational evaluations are an identity certificate, not a grid test.
The product covariance has polynomial entries of degree at most 2 in a.
Starting from uniform estimators, joint GLS subtracts the linear projection
onto 9 contrasts (10 with known variance) of zero mean. The adjustment uses
the inverse of their covariance matrix. The lagwise BLUE uses its blockwise
counterpart with at most 9 contrasts, obtained by zeroing cross-lag blocks
before projecting. The determinant and adjugate formulas bound numerator
and denominator degrees for each loss by 22 and 20. Thus an A-minus-B loss
has degrees at most 42 and 40. The formulas below have degrees at most 12
and 8 in a. Clearing denominators gives polynomials of degree at most 52.
Checking 53 distinct points therefore proves the formulas identically.
All covariance matrices used are positive definite for |a| <= 1/2,
since 1+2a*cos(theta) is positive almost everywhere, and the product
coordinates list each unordered pair exactly once.
"""

from fractions import Fraction as Q
from itertools import combinations_with_replacement


A = (0, 1, 2, 6, 8, 11)
B = (0, 1, 6, 7, 9, 11)
D = 12


def inverse(matrix):
    """Gauss-Jordan inversion, using nonzero leading pivots of SPD matrices."""
    n = len(matrix)
    rows = [list(map(Q, row)) + [Q(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = rows[j][j]
        assert pivot > 0
        rows[j] = [x / pivot for x in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                factor = rows[i][j]
                rows[i] = [x - factor*y for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def total(matrix, rows, columns):
    return sum(matrix[i][j] for i in rows for j in columns)


def losses(marks, a):
    """Return uniform, lagwise BLUE and joint information losses."""
    def r(t):
        return (Q(1), a)[abs(t)] if abs(t) <= 1 else Q(0)

    pairs = list(combinations_with_replacement(marks, 2))
    groups = [[i for i, (x, y) in enumerate(pairs) if y-x == h]
              for h in range(D)]
    assert list(map(len, groups)) == [6, 2, 2, 1, 1, 2, 2, 1, 1, 1, 1, 1]
    V = [[r(x-u)*r(y-v) + r(x-v)*r(y-u) for u, v in pairs]
         for x, y in pairs]
    uniform = [total(V, g, g)/len(g)**2 for g in groups]
    blue = []
    for g in groups:
        precision = inverse([[V[i][j] for j in g] for i in g])
        blue.append(1/sum(map(sum, precision)))

    # Information from the full product precision, including diagonal
    # products as controls even when their expectations are fixed.
    precision = inverse(V)
    info = [[total(precision, g, f) for f in groups] for g in groups]

    # Independent verification by the Gaussian trace formula.
    K = inverse([[r(x-y) for y in marks] for x in marks])
    ordered = [[(i, j) for i, x in enumerate(marks)
                for j, y in enumerate(marks) if abs(y-x) == h]
               for h in range(D)]
    check = [[sum(K[i][u]*K[j][v] for i, j in g for u, v in f)/2
              for f in ordered] for g in ordered]
    assert check == info

    result = []
    for skip in (0, 1):
        joint = inverse([row[skip:] for row in info[skip:]])
        weights = [2*(D-h) if h else D for h in range(skip, D)]
        estimates = [uniform[skip:], blue[skip:],
                     [row[i] for i, row in enumerate(joint)]]
        risks = tuple(sum(w*v for w, v in zip(weights, variances))
                      for variances in estimates)
        assert risks[0] >= risks[1] >= risks[2] > 0
        result.append(risks)
    return result


def differences(z):
    """A minus B as rational functions of z = a**2."""
    lagwise = z*(45-27*z-43*z**2-15*z**3)/((z+3)*(3-2*z-3*z**2))
    free = (z*(55*z**5+273*z**4-201*z**3-2545*z**2+3384*z-1530)
            / ((4-z)*(z+3)*(6-4*z-11*z**2)))
    known = (z*(15*z**5+39*z**4-112*z**3-239*z**2+252*z-85)
             / ((4-z)*(z+1)*(1-3*z**2)))
    return [(5*z, lagwise, free), (5*z, 5*z, known)]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks.")
    print("MA(1) a = 1/3, dimension 12, one replicate")
    print("Variance  Ruler  Uniform  Lagwise BLUE  Joint GLS = Fisher")
    example = [losses(S, Q(1, 3)) for S in (A, B)]
    for i, variance in enumerate(("free", "known")):
        for name, results in zip(("A", "B"), example):
            print(variance, name, *results[i], sep="  ")

    for j in range(-26, 27):
        a = Q(j, 52)
        first, second = losses(A, a), losses(B, a)
        exact = [tuple(x-y for x, y in zip(u, v))
                 for u, v in zip(first, second)]
        assert exact == differences(a*a)
    print("Verified all rational identities at 53 distinct points.")

    # Signs throughout 0 < z <= 1/4 by bounding positive or negative
    # terms at the upper endpoint and dropping terms of the other sign.
    b = Q(1, 4)
    assert 3-2*b-3*b**2 > 0 and 45-27*b-43*b**2-15*b**3 > 0
    assert 6-4*b-11*b**2 > 0 and 1-3*b**2 > 0
    assert 55*b**5+273*b**4+3384*b < 1530
    assert 15*b**5+39*b**4+252*b < 85
    print("For every 0 < |a| <= 1/2, with free or known variance:")
    print("Uniform and lagwise BLUE have lower loss on B.")
    print("Joint GLS and the Fisher bound have lower loss on A.")


if __name__ == "__main__":
    main()
