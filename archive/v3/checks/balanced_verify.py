"""Finite checks for the balanced low-digit construction (standard library).

All four orientations are counted with signed carries. High and low digits
are enumerated separately. Small instances are checked a second way by
intersecting ordinary integer blocks at selected differences modulo T.
The full set of T endpoint deficits is materialized only in the smallest case.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random


M = (1, 2, 5, 15, 17)
P = 21
m = len(M)


def direct(X, Y):
    sums = {x + y for x in X for y in Y}
    assert len(sums) == len(X)*len(Y)
    return sums


def coloring(ell):
    p = 32*ell
    forced = {i % p for i in range(1-ell, ell) if i}
    rng = Random(20261216 + ell)
    for _ in range(1000):
        red = forced | {i for i in range(ell, p-ell+1) if rng.getrandbits(1)}
        blue = set(range(p)) - red
        moves = Counter((b-r) % p for r in red for b in blue)
        minimum = min(moves[s] for s in range(1, p))
        if minimum >= 3*ell:
            assert 0 in blue and forced <= red and not moves[0]
            return p, red, blue, moves, minimum
    raise AssertionError("No admissible coloring found")


def residual(ell, k):
    """Conditional variance from the exact covariance of the binomial MA(k)."""
    def cov(t):
        return F(comb(2*k, k+t), comb(2*k, k)) if abs(t) <= k else F(0)

    offsets = [t for t in range(1-ell, ell) if t]
    rows = [[cov(i-j) for j in offsets] + [cov(i)] for i in offsets]
    for j in range(len(offsets)):
        pivot = rows[j][j]
        assert pivot > 0
        rows[j] = [v/pivot for v in rows[j]]
        for i, row in enumerate(rows):
            if j != i:
                rows[i] = [u - row[j]*v for u, v in zip(row, rows[j])]
    weights = {i: row[-1] for i, row in zip(offsets, rows)}
    assert all(sum(weights[j]*cov(i-j) for j in offsets) == cov(i)
               for i in offsets)
    value = 1 - sum(weights[i]*cov(i) for i in offsets)
    if k == 1:
        assert value == F(1, ell)
    if k == 2:
        assert value == F(2*ell+1, ell*(ell+1)*(ell*ell+ell+1)//2)
    return value


def ordinary_check(U1, U2, V, T, samples, ell, lower):
    """Independent checks with actual, ungrouped positions and no cyclic wrap."""
    v = max(V)
    W = {v-x for x in V}
    Xp, Yp, Xn, Yn = direct(U1, V), direct(U2, V), direct(U1, W), direct(U2, W)

    def search(X, Y):
        by_residue = defaultdict(list)
        for y in Y:
            by_residue[y % T].append(y)

        def matches(h):
            return {(x, y) for x in X for y in by_residue.get((x+h) % T, ())}
        return matches

    plus, minus = search(Xp, Yp), search(Xn, Yn)
    neighbors = [i for i in range(1-ell, ell) if i]
    for h, expected, can_predict in samples:
        (x, y), = plus(h)
        (u, w), = minus(h)
        assert (x, y, u, w) == expected and y-x == w-u
        assert all(x+i not in Xp and y+i not in Yp and w+i not in Yn
                   for i in neighbors)
        assert all(u+i in Xn for i in neighbors) == can_predict
        for i in (-1, 1):
            pos, neg = plus(h+i), minus(h+i)
            assert len(pos) >= lower
            assert Counter(b-a for a, b in pos) == Counter(b-a for a, b in neg)
    return len(samples)


def check(ell, k):
    B = z = ell**(2*k-1)
    p, red, blue, moves, minimum = coloring(ell)
    n, D = p*B, m*z
    L, H = n*z*m, D*P
    T = L*H
    R = {0} | {n+r for r in range(-n//2, n//2) if r % p in red}
    S = {s for s in range(n) if s % p in blue}
    Z = set(range(0, n*z, n))
    U1 = direct({L*x for x in M}, R)
    U2 = direct(S, set(range(0, L, n*z)))
    bases = [[(P+3*H)*j for j in range(D)],
             [x+3*H*(D+i) for i, x in enumerate(M)]]
    V1 = {L*x for x in bases[0]}
    V2 = direct({L*x for x in bases[1]}, Z)
    V, v = V1 | V2, max(V2)
    assert len(V) == 2*D == len({x % T for x in V})
    assert len(R) == 1 + B*len(red) and len(S) == B*len(blue)
    assert {abs(a-b) for a in V for b in V if abs(a-b) < T} == Z
    # The four sums are direct by group separation, unique high labels,
    # and the following low-digit checks. Reflection preserves directness.
    base_values = sorted(L*b for group in bases for b in group)
    assert all(b-a > 2*T+max(Z) for a, b in zip(base_values, base_values[1:]))
    low_X = direct(R, Z)
    low_Y = direct(U2, Z)
    assert max(low_X) < L and max(low_Y) < L
    assert len(low_Y) == len(blue)*(L//p)
    assert all(a % p in blue for a in low_Y)
    # Left cap W + L[0,H-1]. Adding the low deficit Z completes a
    # full L-digit, hence the H translates give [0,T-1] exactly once.
    W = direct(set(range(n)), set(range(0, L, n*z)))
    WZ = direct(W, Z)
    assert len(WZ) == L and min(WZ) == 0 and max(WZ) == L-1
    assert {v-u for u in V} >= Z and len(W)*H*len(Z) == T
    if T <= 300000:
        cap = direct(W, set(range(0, T, L)))
        filled = direct(cap, Z)
        assert len(filled) == T and min(filled) == 0 and max(filled) == T-1

    # High triples are stored as counts plus one witness per residue.
    # Reversing the two V groups and reflecting both preserves each
    # ordinary difference. No reduction modulo T is made at the endpoints.
    kinds = list(product(range(2), repeat=2))
    high, witness = {}, {}
    for a, b in kinds:
        counts = Counter()
        for x, f, g in product(M, bases[a], bases[b]):
            r = (g-f-x) % H
            counts[r] += 1
            if (a, b) == (0, 1):
                witness[r] = x, f, g
        high[a, b] = counts
    main = (0, 1)
    assert len(high[main]) == H and min(high[main].values()) == 1

    # For every nonzero low residue modulo p, count all permissible R
    # digits. Each choice determines its Y digit uniquely modulo L.
    # Full coverage by high triples handles either value of the carry.
    r_counts = Counter(x % p for x in R)
    per_shift = [sum(freq for x, freq in r_counts.items() if (x+t) % p in blue)
                 for t in range(p)]
    assert per_shift[0] == 1
    assert all(per_shift[t] == B*moves[t] + int(t in blue) >= 3*ell*B
               for t in range(1, p))

    # At p|s every orientation requires the R digit to be zero. Low
    # differences are n*d + u where u is a multiple of p in [0,n).
    # Count the d digits and signed carries once, then vary u freely.
    multiples = list(range(0, n, p))
    assert set(multiples) == {x for x in S if x % p == 0}
    offsets = [[0], list(Z)]
    counts_by_digit = [Counter() for _ in range(L//n)]
    for a, b in kinds:
        for shift, f, g in product(range(0, L, n*z), offsets[a], offsets[b]):
            e, rem = divmod(shift+g-f, L)
            assert rem % n == 0
            counts_by_digit[rem//n][a, b, e] += 1
    good = [r for r in range(35, H-34) if r % P == 6]
    assert good
    neighbors = [u for u in range(1-ell, ell) if u]
    assert all(u not in R for u in neighbors)
    assert all(t+u not in low_Y for t in range(0, L, p) for u in neighbors)
    # A minus start has low digit n*(z-1-j) relative to the reflected
    # group minimum. These are ordinary integer tests including j=z-1.
    for j in range(z):
        center = n*(z-1-j)
        assert center in low_X
        assert all(center+u in low_X for u in neighbors) == (j < z-1)
    unique = usable = 0
    examples = []
    for r in good:
        x, f, g = witness[r]
        assert high[main][r] == 1 and x == 17 and g % H == 2
        for digit, low_counts in enumerate(counts_by_digit):
            j = digit % z
            assert low_counts[0, 1, 0] == 1
            if not j:
                continue
            number = sum(freq*high[a, b][(r-e) % H]
                         for (a, b, e), freq in low_counts.items())
            assert number == 1
            unique += B
            if j < z-1:
                usable += B
            # The offsets of the actual pair vary affinely with u.
            # Check both extreme multiples, covering the first and last
            # possible S positions for this digit.
            for u in (0, n-p):
                s = n*digit + u
                y0 = n*z*(digit//z) + u
                assert s < L and s % p == 0 and y0 in U2 and s-y0 in Z
                xp, yp = L*(x+f), L*g+s
                xn, yn = L*x+v-L*g-n*j, v-L*f+y0
                assert yp-xp == yn-xn and (yp-xp) % T == s+L*r
                if ((r == good[0] and digit == 1 and u == 0) or
                    (r == good[-1] and digit == L//n-1 and u == n-p)):
                    examples.append((s+L*r, (xp, yp, xn, yn), j < z-1))
    # An available primary pair suffices on the denominator side even
    # when other orientations occur and uniqueness fails.
    primary = H*m*B*(z-1)
    assert unique == len(good)*m*B*(z-1)
    assert usable == len(good)*m*B*(z-2)
    assert (usable == 0) == (z == 2)
    assert len(examples) == 2
    print(f"ell={ell}, k={k}, B=z={B}, p={p}, n={n}, T={T}")
    print(f"  Red bit mask (least significant bit is residue 0): "
          f"{sum(1 << i for i in red):x}")
    print(f"  Minimum red-to-blue count={minimum}, "
          f"minimum primary nonrare count={min(per_shift[1:])}")
    print(f"  Certified unique rare residues={unique}, usable among them={usable}")
    print(f"  Predictable primary rare residues without uniqueness={primary}")
    print(f"  Left cap size={len(W)*H}, distinct deficits with Z={T}")
    if B <= 5:
        tested = ordinary_check(U1, U2, V, T, examples, ell, 3*ell*B)
        print(f"  Direct integer checks in both signs={tested} plus adjacent lags")
    print(f"  Exact interpolation residual for binomial MA({k})={residual(ell, k)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions before running these checks.")
    for parameters in [(2, 1), (3, 1), (4, 1), (5, 1), (3, 2)]:
        check(*parameters)
    print("All checks passed. The overlap is empty when z=2.")
