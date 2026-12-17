"""Exact finite checks of the mixed-filter example. Standard library only."""


def encode(points):
    return sum(1 << x for x in points)


def acf(points, d):
    b = encode(points)
    return [(b & (b >> h)).bit_count() for h in range(d)]


def check(l):
    N, D, T = 18 * l - 1, 144 * l, 3 * l + 1
    d, star = D * T, D * T - 18 * l
    X = set(range(l)) | {l + i for i in range(16 * l) if i.bit_count() % 2}
    Y = {N - i for i in (set(range(N + 1)) - X) | {0}}
    W = set(range(N + 1, D - N - 1))
    R = X | W | {D - 1 - y for y in Y}
    low = acf(R, D) + [0]
    assert low[D - 1 - N] == 1
    assert all(200 * low[h] >= D - h for h in range(D) if h != D - 1 - N)
    assert N in Y and N - 1 not in Y and N not in X
    S = set(range(l + 1)) | {2 * l, 3 * l}
    SS = {3 * l - i for i in S}
    v = acf(S, T) + [0]
    assert acf(SS, T) == v[:-1]
    assert v[0] == l + 3 and v[l] == 3 and v[2 * l] == 2
    assert all(v[t] == l + 1 - t for t in range(1, l))
    assert all(v[t] == 1 for t in range(l + 1, T) if t != 2 * l)
    m = [v[t] * low[u] + v[t + 1] * low[D - u]
         for t in range(T) for u in range(D)]
    assert min(m) == m[star] == 1
    assert all(m[star + k] >= l // 4 for k in range(1, l + 1))
    if l <= 4:
        for s in S, SS:
            marks = {p + D * i for i in s for p in R}
            assert acf(marks, d) == m
            assert (0 in marks and star in marks and star + 1 not in marks)
            assert {i for i in marks if i + star in marks} == {0}
            expanded = marks | {i - 1 for i in marks}
            expacf = acf({i + 1 for i in expanded}, d)
            assert all(expacf[h] <= 2 * m[h] + m[abs(h - 1)]
                       + (m[h + 1] if h < d - 1 else 0) for h in range(d))
    jump = max(max(m[abs(h - 1)], m[h+1] if h + 1 < d else 0) / m[h]
               for h in range(d) if h != star)
    assert jump < 5000
    lo = (7 * l + 2) // 3
    hi = 8 * l // 3
    if l >= 8:
        assert set(range(lo, hi + 1)).issubset(SS)
        assert (lo - l) * D + min(W) - max(W) >= D * (l + 1)
        assert (hi - l) * D + max(W) - min(W) < D * (2 * l)
    print(l, d, star, m[star - 1], m[star + 1], round(jump, 3))


if __name__ == "__main__":
    print("l d exceptional_lag left_count right_count max_other_neighbor_ratio")
    for j in range(1, 8):
        check(1 << j)
