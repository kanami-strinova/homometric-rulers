"""Exact finite checks for the low-multiplicity lag construction.

This script uses only the Python standard library. It retains ordinary integer
positions, grouping directed pairs only when counting residues. In each test
it also checks a translated two-block main array at selected long lags without
constructing the entire array. Endpoint completion and the asymptotic limit
are separate arguments.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product


def direct(X, Y):
    Z = {x + y for x in X for y in Y}
    assert len(Z) == len(X) * len(Y)
    return Z


def correlation(t):
    return F(1) if not t else F(1, 2) if abs(t) == 1 else F(0)


def interpolation(ell):
    """Solve the finite MA(1) normal equations by rational elimination."""
    offsets = [i for i in range(1 - ell, ell) if i]
    rows = [[correlation(i - j) for j in offsets] + [correlation(i)]
            for i in offsets]
    for j in range(len(offsets)):
        pivot = rows[j][j]
        assert pivot > 0
        rows[j] = [x / pivot for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                rows[i] = [x - row[j] * y for x, y in zip(row, rows[j])]
    beta = {i: row[-1] for i, row in zip(offsets, rows)}
    assert all(b == (-1)**(abs(i) + 1) * F(ell - abs(i), ell)
               for i, b in beta.items())
    variance = 1 - sum(b * correlation(i) for i, b in beta.items())
    assert variance == F(1, ell)
    return beta, variance


def quadratic_variance(weights):
    """Wick variance for positive long-lag products with exact coefficients."""
    assert all(y - x > 2 for x, y in weights)
    # The reversed pairing vanishes. The direct pairing has at most nine
    # nonzero entries in a row, independent of the number of positions.
    return sum(a * weights.get((x + i, y + j), 0) * correlation(i) * correlation(j)
               for (x, y), a in weights.items()
               for i, j in product(range(-1, 2), repeat=2))


def check_estimator(lag, pairs, beta, B, residual):
    """Construct an estimator that is unbiased for every Toeplitz parameter."""
    (x, y), = pairs[lag]
    predictor = Counter({(x, y): F(1)})
    repair = Counter()
    for u, b in beta.items():
        adjacent = pairs[lag - u]
        assert len(adjacent) >= B and (x + u, y) in adjacent
        predictor[x + u, y] -= b
        for pair in adjacent:
            repair[pair] += b / len(adjacent)
    assert quadratic_variance(predictor) == residual
    weights = predictor.copy()
    weights.update(repair)
    mass = Counter()
    for (i, j), value in weights.items():
        mass[j - i] += value
    assert mass[lag] == 1 and all(v == 0 for h, v in mass.items() if h != lag)
    # Variances of the repair averages are bounded by 3/(2B), and
    # covariances vanish at lag separations greater than two.
    bound = F(15, 2 * B) * sum(b * b for b in beta.values())
    assert quadratic_variance(repair) <= bound
    variance = quadratic_variance(weights)
    assert 0 < variance <= 2 * (residual + bound)
    return variance


def test(B, ell, z):
    assert B >= 2 and ell >= 2 and z >= 2
    # Two base-seven digits from a Singer set, with all carries retained.
    P = 49
    M = sorted(7 * a + b for a, b in product((1, 2, 4), repeat=2))
    m, H = len(M), len(M) * P
    assert len({(x - y) % P for x in M for y in M}) == P
    n = B * ell
    L, T = n * z, n * z * H
    R = {0} | {n + r for r in range(-n, n) if -n <= 2*r < n and r % ell}
    S, Z = set(range(0, n, ell)), set(range(0, L, n))
    assert len(R) == n - B + 1
    assert direct(S, Z) == set(range(0, L, ell))
    U1, U2 = direct({L * x for x in M}, R), S
    bases = [[(P + 3*H) * j for j in range(m)],
             [x + 3*H * (m+i) for i, x in enumerate(M)]]
    low = [{0}, Z]
    V = {L * a + b for A, D in zip(bases, low) for a in A for b in D}
    v = max(V)
    assert len(V) == m * (z+1) == len({b % T for b in V})
    assert {abs(x-y) for x in V for y in V if abs(x-y) < T} == Z
    Xp, Yp = direct(U1, V), direct(U2, V)
    Xn, Yn = direct(U1, {v-x for x in V}), direct(U2, {v-x for x in V})
    assert len(Xp) == len(Xn) and len(Yp) == len(Yn)
    # Independently check the grouping on the smallest template by direct
    # enumeration in both signs, before any reduction modulo T.
    brute = None
    if len(Xp) * len(Yp) <= 50000:
        ordinary = Counter(y - x for x in Xp for y in Yp)
        assert ordinary == Counter(y - x for x in Xn for y in Yn)
        brute = Counter()
        for h, count in ordinary.items():
            brute[h % T] += count
    # Left endpoint digits [0,n-1] + L[0,H-1] replace the original
    # arithmetic progression. The remaining low deficit comes from V.
    assert {v - u for u in V} >= Z
    assert direct(set(range(n)), Z) == set(range(L))
    assert n <= L and L - n + 1 > max(Z)

    # Separate high and low enumeration avoids a Cartesian product of
    # full arrays. Low digit keys retain the signed carry and the actual
    # tuple, even if a low difference is less than -L.
    orientations = list(product(range(2), repeat=2))
    high, digits = {}, {}
    for a, b in orientations:
        hi, lo = defaultdict(list), defaultdict(list)
        for u, f, g in product(M, bases[a], bases[b]):
            hi[(g-f-u) % H].append((u, f, g))
        for r, s, f, g in product(R, S, low[a], low[b]):
            e, j = divmod(s + g - r - f, L)
            lo[j, e].append((r, s, f, g))
        high[a, b], digits[a, b] = hi, lo
    carries = sorted({e for lo in digits.values() for j, e in lo})
    assert carries == [-2, -1, 0]
    main = (0, 1)
    assert len(high[main]) == H
    for s in range(L):
        count = sum(len(digits[main].get((s, e), ())) for e in carries)
        assert count == (B if s % ell else 1)
    # For each s, group the high multiplicities over H residues. No
    # array of size T or of size |X|*|Y| is stored.
    labels = {o: [len(high[o].get(h, ())) for h in range(H)]
              for o in orientations}
    nr_min, rare, unique, clustered, boundary, wrap = B * m**3, 0, 0, 0, 0, 0
    total = 0
    neighbors = [i for i in range(1-ell, ell) if i]
    examples = {}
    for s in range(L):
        counts = [0] * H
        for o in orientations:
            for e in carries:
                multiplicity = len(digits[o].get((s, e), ()))
                if multiplicity:
                    for h, c in enumerate(labels[o]):
                        counts[(h + e) % H] += c * multiplicity
        total += sum(counts)
        if brute is not None:
            assert all(brute[h*L+s] == count for h, count in enumerate(counts))
        if s % ell:
            nr_min = min(nr_min, min(counts))
            continue
        rare += H
        assert min(counts) >= 1
        (r, t, f, g), = digits[main][s, 0]
        assert r == f == 0 and t + g == s and g == (s // n) * n
        for h, count in enumerate(counts):
            if count != 1:
                continue
            unique += 1
            (u, a, b), = high[main][h]
            xp, yp = L*(u+a), L*b + s
            xn, yn = L*u + v - L*b - g, v - L*a + t
            assert xp in Xp and yp in Yp and xn in Xn and yn in Yn
            assert yp - xp == yn - xn
            assert (yp - xp) % T == h * L + s
            assert all(xp+i not in Xp and yp+i not in Yp and yn+i not in Yn
                       for i in neighbors)
            surrounded = all(xn+i in Xn for i in neighbors)
            if s // n < z - 1:
                assert surrounded
                clustered += 1
                if s in (0, n*(z-1)-ell):
                    examples.setdefault(s, (xp, yp, xn, yn))
            else:
                boundary += 1
                assert surrounded == (u-1 in M)
                wrap += int(surrounded)
    assert nr_min >= B and total == len(Xp) * len(Yp)
    assert unique == clustered + boundary and clustered and boundary
    assert len(examples) == 2
    beta, residual = interpolation(ell)
    print(f"B={B}, ell={ell}, z={z}, n={n}, P={P}, T={T}, carries={carries}")
    print(f"  Total directed pairs={total}, minimum nonrare multiplicity={nr_min}")
    if brute is not None:
        print("  Direct enumeration in both signs agrees with grouped counts.")
    print(f"  Rare residues={rare}, unique={unique}, interior={clustered}, "
          f"last digit={boundary}, clustered in last digit={wrap}")
    print(f"  Exact conditional variance given the two runs={residual}")

    # Lift two representative residues into long ordinary lags. The
    # arithmetic progressions have N translates each. We enumerate only
    # compatible block pairs and solve the index congruence, verifying
    # the actual starts for every lag used by the unbiased correction.
    width = max(U1 | U2) + v
    step = (width + 1) // T + 2
    N = 40 * step + 1
    base = 2 * step * N
    left = T * step * (N//2)
    right = T * (base + N*(N//2))
    assert step*T > width + ell
    assert T*(base - step*(N-1)) > width + ell
    assert N*T > width + ell

    def cross(X, Y, targets):
        by_residue = defaultdict(list)
        for y in Y:
            by_residue[y % T].append(y)
        result = {}
        for target in targets:
            pairs = set()
            for x in X:
                for y in by_residue.get((target+x) % T, ()):
                    F0 = (target-y+x)//T - base
                    i = (-F0 * pow(step, -1, N)) % N
                    j = (F0 + step*i)//N
                    assert 0 <= j < N
                    u = x + T*step*i
                    w = y + T*(base + N*j)
                    assert w-u == target
                    pairs.add((u, w))
            result[target] = pairs
        return result

    for s, (xp, yp, xn, yn) in examples.items():
        lag = right + yp - left - xp
        targets = range(lag-ell+1, lag+ell)
        # Exclude within-type pairs at these lags by their shift ranges.
        assert min(targets) > T*step*(N-1) + width
        assert all(min(g % (T*N), (-g) % (T*N)) > width for g in targets)
        plus = cross(Xp, Yp, [lag])
        minus = cross(Xn, Yn, targets)
        assert plus[lag] == {(left+xp, right+yp)}
        assert minus[lag] == {(left+xn, right+yn)}
        variance = check_estimator(lag, minus, beta, B, residual)
        print(f"  s={s}, ordinary lag={lag}, unbiased contrast variance={variance}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions before running these checks.")
    for case in [(2, 2, 2), (5, 3, 3), (24, 4, 4), (32, 6, 3)]:
        test(*case)
    print("All grouped and ordinary-lag checks passed.")
