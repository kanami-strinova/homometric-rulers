"""Finite exact integer checks for the two-step filter; no statistical risk simulation."""
from fractions import Fraction


def count(a, n):
    bits = sum(1 << x for x in a)
    return [(bits & (bits >> h)).bit_count() for h in range(n)]


def period_average(h, j, d):
    # Four times the average of cos(h theta)cos(j theta) over the 2d grid.
    return sum(int((h * s + j * t) % (2 * d) == 0) for s in (-1, 1) for t in (-1, 1))


def diagonal_check(d, p):
    # Apply F=Q_1P_1+Q_2P_2 to every basis column. Factor 2 for half-coefficients.
    for s in (-1, 1):
        for h in range(d):
            for j in range(d):
                k = 2 if j % p in (1, p-1) else 1
                coef = 2*int(h == j) - (s**k)*(int(abs(h-k) == j) + int(h+k == j))
                avg8 = coef * period_average(h, j, d)
                assert avg8 == (0 if h != j else 8 if h == 0 else 2 if h == 1 else 4)


def test(p, W):
    L, D, d = p*W, p*W**2, 4*p*W**2
    tail = set(range(D-L, D))
    early = set(range(0, D-L, p))
    R = early | tail
    A = {z + d0*D for d0 in (0, 1, 3) for z in R}
    B = {z + d0*D for d0 in (0, 2, 3) for z in R}
    assert A != B and A != {d-1-v for v in B}
    assert len(A) == len(B) == 3*(W**2 - W + p*W)
    m = count(A, d)
    assert m == count(B, d) and min(m) > 0
    low = count(R, D+1)
    for u in range(D+1):
        # Number of early p-multiples in [D-L-u,D-u).
        lb, ub = max(D-L-u, 0), min(D-L, D-u)
        cross = max(0, (ub+p-1)//p - (lb+p-1)//p)
        within = max(0, D-L-u)//p if u%p == 0 else 0
        assert max(0, L-u) + within + cross == low[u]
        if u < D:
            assert 3*low[u]+low[D-u] == m[u]
    assert all(m[u] == 4*W for u in range(L, D//2+1) if u%p != 0)
    I = [u for u in range((L+7)//8, L//2+1) if u%p != 0]
    assert all(L <= m[u] <= 4*L for u in I)
    for k in range(1, p):
        special = [u for u in I if (u+k)%p == 0]
        assert 8*len(special) >= W
        assert all(m[u+k] >= W**2 for u in special)
    pad = m+[0, 0]
    for h in range(d):
        # Fourier projection equals the count of the two congruence classes.
        f = int((h-1)%p == 0)+int((h+1)%p == 0)
        k = 1+f
        assert (h-k)%p != 0 and (h+k)%p != 0
        assert max(pad[abs(h-k)], pad[h+k]) <= m[h]+36
        assert 2*m[h]+pad[abs(h-k)]+pad[h+k] <= 76*m[h]
    result = []
    for marks in (A, B):
        inflated = [count(marks | {j+k for j in marks}, d) for k in (1, 2)]
        result.append(max(Fraction(inflated[int(h%p in (1, p-1))][h], m[h])
                          for h in range(d)))
    return d, result[0], result[1]


if __name__ == "__main__":
    for p in range(5, 11):
        for d in range(3, 31):
            diagonal_check(d, p)
    print("Exact phase reconstruction checks: 336 (d,p,sign) cases.")
    print("p W d max_mixed_A max_mixed_B")
    for p in (5,6,7,11,17):
        for W in (8,16,32):
            print(p,W,*test(p,W))
