"""Exact finite check of the Fisher rank update after completing a ruler.

Run with Python 3 and the standard library. With normalized Haar measure,
take f(theta) = pi |sin(theta)| on |theta| <= pi/2 and zero elsewhere on
[-pi, pi]. Its moments are r_j = integral_0^1 T_j(x) dx by x = cos(theta).
Here T_j is the Chebyshev polynomial, so every entry is rational. The
density is positive on an open interval and has a spectral gap. We fit
all d local covariance coordinates, including lag zero, before and after
adding a mark. The main information need not be invertible.
"""

from fractions import Fraction as Q
from itertools import combinations_with_replacement


def moments(d):
    # sin(t) cos(jt) = [sin((1+j)t) + sin((1-j)t)] / 2.
    def integral(k):
        return Q(1 - (1, 0, -1, 0)[k % 4], k) if k else Q(0)

    r = [(integral(1+j) + integral(1-j))/2 for j in range(d)]
    assert r[:4] == [1, Q(1, 2), Q(-1, 3), Q(-1, 2)]
    return r


def transpose(A):
    return list(map(list, zip(*A)))


def mul(A, B):
    columns = transpose(B)
    return [[sum(x*y for x, y in zip(row, col)) for col in columns]
            for row in A]


def subtract(A, B):
    return [[x-y for x, y in zip(row, other)] for row, other in zip(A, B)]


def inverse(A):
    """Exact Gauss-Jordan inversion for a positive definite matrix."""
    rows = [list(map(Q, row)) + [Q(i == j) for j in range(len(A))]
            for i, row in enumerate(A)]
    for j in range(len(A)):
        p = rows[j][j]
        assert p > 0
        rows[j] = [x/p for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [x-row[j]*y for x, y in zip(row, rows[j])]
    return [row[len(A):] for row in rows]


def psd_rank(A):
    """Check positive semidefiniteness and count exact nonzero pivots."""
    assert A == transpose(A)
    rank = 0
    while A:
        p, v = A[0][0], A[0][1:]
        A = [row[1:] for row in A[1:]]
        assert p >= 0
        if not p:
            assert not any(v)
            continue
        rank += 1
        A = [[x-y*z/p for x, z in zip(row, v)] for row, y in zip(A, v)]
    return rank


def trace_information(S, r):
    # I_ij = tr(K M_i K M_j)/2 from the Gaussian likelihood.
    K = inverse([[r[abs(x-y)] for y in S] for x in S])
    groups = [[(i, j) for i, x in enumerate(S) for j, y in enumerate(S)
               if abs(y-x) == h] for h in range(len(r))]
    return [[sum((K[i][u]*K[j][v] for i, j in g for u, v in h), Q(0))/2
             for h in groups] for g in groups]


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    S = (0, 1, 4, 10, 12, 17)
    full = S + (15,)
    d = max(full) + 1
    r = moments(d)
    pairs = list(combinations_with_replacement(S, 2))
    n = len(pairs)
    pairs += [(x, 15) for x in full]
    added = len(pairs) - n
    assert added == (len(full)*(len(full)+1) - len(S)*(len(S)+1))//2
    # One row per unordered product. Keep zero columns for missing lags.
    D = [[int(abs(y-x) == h) for h in range(d)] for x, y in pairs]
    V = [[r[abs(x-u)]*r[abs(y-v)] + r[abs(x-v)]*r[abs(y-u)]
          for u, v in pairs] for x, y in pairs]
    D1, D2 = D[:n], D[n:]
    missing = [h for h, col in enumerate(transpose(D1)) if not any(col)]
    assert missing == [14, 15]
    V11 = [row[:n] for row in V[:n]]
    V21 = [row[:n] for row in V[n:]]
    V22 = [row[n:] for row in V[n:]]
    P = inverse(V11)
    I0 = trace_information(S, r)
    I1 = trace_information(full, r)
    assert I0 == mul(transpose(D1), mul(P, D1))
    assert I1 == mul(transpose(D), mul(inverse(V), D))
    assert psd_rank(I0) == d-len(missing) and psd_rank(I1) == d

    C = mul(V21, P)
    residual = subtract(D2, mul(C, D1))
    Schur = subtract(V22, mul(C, transpose(V21)))
    update = subtract(I1, I0)
    assert update == mul(transpose(residual), mul(inverse(Schur), residual))
    rank = psd_rank(update)
    assert rank <= added
    selected = [h for h in range(1, d//2+1) if sum(row[h] for row in D1) == 1]
    subrank = psd_rank([[update[i][j] for j in selected] for i in selected])
    assert subrank <= rank < len(selected)
    print("Spectral gap, exact rational arithmetic, lag zero included")
    print("Main marks", S, "added mark 15, dimension", d)
    print("Missing main lags", missing, "full ruler complete")
    print("Gaussian trace and product information agree on both samples")
    print("Information ranks", psd_rank(I0), psd_rank(I1))
    print("Schur update positive semidefinite, rank", rank, "bound", added)
    print("Unique main lags <= d/2", selected)
    print("Unchanged information directions on selected lags",
          len(selected)-subrank)


if __name__ == "__main__":
    main()
