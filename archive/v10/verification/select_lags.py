"""Minimize the explicit local lag-selection criterion using a segment tree.

For given counts and model inputs the optimizer uses O(d log d) unit-cost
arithmetic/comparison operations and O(d) stored numbers. Counting pairs and
running validation are separate tasks. This is not a bound on bit complexity.
Big-integer costs depend on the denominators. Pass integers or Fractions for
exact arithmetic. A float is interpreted as its exact binary rational value.
The optional example checks certify the optimizer for the true logarithm.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, groupby
from math import isqrt
from random import Random


class _SegmentTree:
    """Active leaves are globally ordered by increasing (count, lag)."""

    def __init__(self, d):
        self.base = 1 << (d - 1).bit_length()
        self.count = [0] * (2 * self.base)
        self.mass = [0] * (2 * self.base)
        self.last = [0] * (2 * self.base)

    def insert(self, position, weight):
        """Activate one leaf and update one root path."""
        i = self.base + position
        if self.count[i]:
            raise ValueError("Position already active.")
        self.count[i] = 1
        self.mass[i] = self.last[i] = weight
        while i > 1:
            i //= 2
            a, b = 2 * i, 2 * i + 1
            self.count[i] = self.count[a] + self.count[b]
            self.mass[i] = self.mass[a] + self.mass[b]
            self.last[i] = self.last[b] if self.count[b] else self.last[a]

    def optimum(self, total, price, lam, quadratic):
        """Find the shortest best prefix in a single descent.

        With remaining reciprocal mass S the residual cost is
        lam*S + quadratic*S**2. For a block of mass b whose last weight
        is w, accepting the final item saves w*(lam + quadratic*(2*(S-b)+w)).
        The savings along an ordered prefix are nonincreasing. Thus an
        entire block is worth taking if and only if this last saving
        strictly exceeds the price. Equality is resolved toward fewer lags.
        """
        i, length, S = 1, 0, total
        while self.count[i]:
            # Test the left block, or the item itself at a leaf.
            left = 2 * i if i < self.base else i
            if not self.count[left]:
                i = left + 1
                continue
            w = self.last[left]
            after = S - self.mass[left]
            if w * (lam + quadratic * (2 * after + w)) > price:
                length += self.count[left]
                S = after
                nxt = left + 1
            else:
                nxt = left
            if i >= self.base:
                break
            i = nxt
        return length, S


def criterion(m, J, H, n, r2, lam):
    """Evaluate (Delta_J, Phi(J)) directly, independently of the sweep."""
    H, r2, lam = map(Fraction, (H, r2, lam))
    J = frozenset(J)
    cells = Counter((h // H, m[h].bit_length() - 1) for h in J)
    delta = max((count * min(1, (1 << j) / H) ** 2
                 for (_, j), count in cells.items()), default=0)
    residual = sum(Fraction(1, m[h]) for h in range(len(m)) if h not in J)
    u = lam * residual
    return delta, H ** 3 * (1 + delta + Fraction(len(J), n)) + u + r2 * u ** 2


def select_lags(m, H, n, r2, lam):
    """Return an optimal frozenset of lag indices and its exact criterion.

    m[h] is the positive integer count for h=0,...,d-1. H is the cell width,
    n the sample size, r2 the squared radius and lam the positive multiplier.
    Ties favor smaller sets, then smaller thresholds, then increasing (m,h).
    """
    H, r2, lam = map(Fraction, (H, r2, lam))
    d = len(m)
    if not d or min(H, r2, lam) <= 0 or not isinstance(n, int) or n < 1:
        raise ValueError("Require d,n >= 1 and H,r2,lam > 0.")
    if any(not isinstance(m[h], int) or m[h] < 1 for h in range(d)):
        raise ValueError("Every lag must have a positive integer count.")

    beta = H ** 3
    order = sorted(range(d), key=lambda h: (m[h], h))
    weights = [Fraction(1, m[h]) for h in order]
    total = sum(weights)
    cells = [(h // H, m[h].bit_length() - 1) for h in order]
    threshold = [0] * d
    # Stable cell sorting preserves global order among members of one cell.
    positions = sorted(range(d), key=cells.__getitem__)
    for (_, j), group in groupby(positions, key=cells.__getitem__):
        cost = min(1, (1 << j) / H) ** 2
        for rank, pos in enumerate(group, start=1):
            threshold[pos] = rank * cost

    # For a cap t on Delta, each cell admits its first floor(t/cell_weight)
    # lags. Any other feasible set can be sorted within its cells without
    # increasing the residual. Globally the first ell active lags therefore
    # attain the smallest residual of any feasible set of cardinality ell.
    tree = _SegmentTree(d)
    price, quadratic = beta / n, r2 * lam ** 2
    best = (beta + lam * total + r2 * (lam * total) ** 2, 0, 0)
    events = sorted(range(d), key=threshold.__getitem__)
    for t, group in groupby(events, key=threshold.__getitem__):
        for pos in group:
            tree.insert(pos, weights[pos])

        # Activate all equal thresholds before examining this cap.
        size, S = tree.optimum(total, price, lam, quadratic)
        value = beta * (1 + t) + price * size + lam * S + quadratic * S ** 2
        best = min(best, (value, size, t))

    # Charging the cap can only overestimate the actual Delta. Every
    # attainable nonzero Delta occurs among the swept thresholds, so this
    # relaxation is exact after minimizing over caps (including zero).
    value, size, cap = best
    active = [h for pos, h in enumerate(order) if threshold[pos] <= cap]
    J = frozenset(active[:size])
    return J, value


def _exhaustive_checks():
    """Compare with every subset on rational instances, including ties."""
    frac = Fraction
    cases = [
        ((1,), 1, 1, 1, 1),  # Exact tie between the empty and full sets.
        ((2, 2, 2, 2), 2, 3, frac(1, 2), frac(1, 100)),
        ((1,) * 8, 2, 1, 1, 1000),
        ((3, 2, 3, 4, 2, 1, 1), frac(5, 2), 2, frac(1, 4), frac(7, 3)),
        ((5, 3, 3, 1, 2, 1, 1, 1), 4, 6, frac(1, 9), 3),
    ]
    rng = Random(74019)
    for d in range(1, 10):
        for _ in range(30):
            m = tuple(rng.randint(1, 9) for _ in range(d))
            cases.append((m, frac(rng.randint(1, 15), rng.randint(1, 5)),
                          rng.randint(1, 16), frac(1, rng.randint(1, 10)),
                          frac(rng.randint(1, 80), rng.randint(1, 10))))
    checked = 0
    for m, H, n, r2, lam in cases:
        J, result = select_lags(m, H, n, r2, lam)
        expected = min((criterion(m, subset, H, n, r2, lam)[1], size)
                       for size in range(len(m) + 1)
                       for subset in combinations(range(len(m)), size))
        assert criterion(m, J, H, n, r2, lam)[1] == result
        assert (result, len(J)) == expected, (m, H, n, r2, lam, J, result, expected)
        checked += 1 << len(m)
    assert not select_lags(*cases[0])[0]
    assert not select_lags(*cases[1])[0]
    assert len(select_lags(*cases[2])[0]) == 8
    print(f"Exact checks: {len(cases)} instances, {checked} subsets.")


def _descent_checks():
    """Test dynamic prefixes, exact marginal ties and incomplete trees."""
    rng = Random(126037)
    tested = 0
    for d in (1, 2, 3, 5, 8, 13, 16, 17, 31, 32, 33, 64, 73):
        weights = sorted((Fraction(1, rng.randint(1, 15)) for _ in range(d)),
                         reverse=True)
        total = sum(weights)
        events = list(range(d))
        rng.shuffle(events)
        lam, quadratic = Fraction(13, 17), Fraction(7, 23)
        tree = _SegmentTree(d)
        active = []
        assert tree.optimum(total, 1, lam, quadratic) == (0, total)
        for pos in events:
            tree.insert(pos, weights[pos])
            active.append(weights[pos])
            active.sort(reverse=True)
            residuals = [total]
            for w in active:
                residuals.append(residuals[-1] - w)
            costs = [lam * s + quadratic * s ** 2 for s in residuals]
            i = rng.randrange(len(active))
            tie = costs[i] - costs[i+1]
            for price in (tie, tie / 2, 2 * tie, Fraction(1, 1000), 100):
                expected = min(range(len(costs)), key=lambda k: costs[k] + price*k)
                actual = tree.optimum(total, price, lam, quadratic)
                assert actual == (expected, residuals[expected]), (d, pos, price)
                tested += 1
    print(f"Independent prefix scans: {tested} queries including exact ties.")


def _cap_checks():
    """Independently scan every admissible cap and prefix at rational H.

    The test uses a direct capacity test, sorted prefix costs and the
    actual Delta of the chosen subset. It does not use a segment tree.
    """
    rng = Random(426021)
    cases = prefixes = 0
    for H in map(Fraction, (1, '6/5', '5/3', 2, '5/2', '11/3', 4, '37/5',
                            9, '65/2')):
        for d in (2, 5, 12, 31, 64):
            for trial in range(3):
                m = tuple(rng.randint(1, min(15, d)) for _ in range(d))
                n = rng.randint(1, 3 * d)
                r2 = Fraction(1, rng.randint(1, 25))
                lam = (Fraction(1, 7), H ** 3, H ** 3 * 20)[trial]
                order = sorted(range(d), key=lambda h: (m[h], h))
                cell = [(h // H, m[h].bit_length() - 1) for h in range(d)]
                unit = [min(1, (1 << j) / H) ** 2 for _, j in cell]
                capacities = Counter(cell)
                caps = {0} | {k * unit[h] for h in range(d)
                              for k in range(1, capacities[cell[h]] + 1)}
                best = None
                for cap in sorted(caps):
                    taken = Counter()
                    subset = []
                    for h in [None] + order:
                        if h is not None:
                            if (taken[cell[h]] + 1) * unit[h] > cap:
                                continue
                            taken[cell[h]] += 1
                            subset.append(h)
                        delta, cost = criterion(m, subset, H, n, r2, lam)
                        assert delta <= cap
                        key = (cost, len(subset), delta)
                        if best is None or key < best:
                            best, reference = key, frozenset(subset)
                        prefixes += 1
                J, result = select_lags(m, H, n, r2, lam)
                assert (result, J) == (best[0], reference), (m, H, n, r2, lam)
                cases += 1
    print(f"Direct caps: {cases} instances, {prefixes} prefixes, 10 cell widths.")


def _figure_counts(D0):
    low = set(range(0, D0, 2)) | set(range(D0 - isqrt(D0), D0))

    def counts(blocks):
        points = sorted(i + j * D0 for i in low for j in blocks)
        out = [0] * (4 * D0)
        for i, x in enumerate(points):
            for j in range(i + 1):
                out[x - points[j]] += 1
        return out

    m = counts((0, 1, 3))
    assert m == counts((0, 2, 3)) and min(m) > 0
    return m


def _figure_checks():
    # At a=-1/2, r=1/15 the regularized spectral minimum is 1/16.
    H, r2 = 4, Fraction(1, 225)
    # Bound log(2) = 2 atanh(1/3) by a partial sum and a geometric tail.
    terms = 24
    log_lo = sum(Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1))
                 for j in range(terms))
    power = 2 * terms + 1
    log_hi = log_lo + Fraction(2, power * 3 ** power) * Fraction(9, 8)
    print("d |J| Delta Phi_best Phi_empty Phi_full")
    for D0 in (16, 64, 256, 1024):
        m = _figure_counts(D0)
        d = n = len(m)
        exponent = (4 * d).bit_length() - 1
        assert 1 << exponent == 4 * d
        endpoints = [exponent * x / (n * r2) for x in (log_lo, log_hi)]
        answers = [select_lags(m, H, n, r2, lam) for lam in endpoints]
        # For any fixed pair of sets, the difference of the two objectives
        # is monotone in positive lam: its derivative has sign S_1 - S_2.
        # The common endpoint minimizer is therefore optimal throughout.
        assert answers[0][0] == answers[1][0]
        J = answers[0][0]
        delta = criterion(m, J, H, n, r2, endpoints[0])[0]
        columns = []
        for choice in (J, (), range(d)):
            bounds = [criterion(m, choice, H, n, r2, lam)[1] for lam in endpoints]
            rounded = [round(x * 10 ** 8) for x in bounds]
            assert rounded[0] == rounded[1]
            whole, digits = divmod(rounded[0], 10 ** 8)
            columns.append(f"{whole}.{digits:08d}")
        print(d, len(J), delta, *columns)


if __name__ == "__main__":
    print("Lag selection: O(d log d) unit-cost arithmetic/comparisons, O(d) numbers.")
    print("Pair counting, validation and bit complexity are excluded.")
    _exhaustive_checks()
    _descent_checks()
    _cap_checks()
    _figure_checks()
