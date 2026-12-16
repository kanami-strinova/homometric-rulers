"""Independent exact checks of the split low digits and the two contrasts."""
from fractions import Fraction as F
from itertools import product


def direct(X, Y):
    Z = {x+y for x in X for y in Y}
    assert len(Z) == len(X)*len(Y)
    return Z


def check(q, digits, p, z):
    c = q+1
    M = sorted(sum(a*p**i for i, a in enumerate(d))
               for d in product(digits, repeat=z))
    m, P = len(M), p**z
    L, H, T = q*m, m*P, q*m*m*P
    assert m > 4*(c+1)
    assert len({(x-y) % P for x in M for y in M}) == P
    U1 = direct({L*x for x in M}, set(range(0, q, 2)))
    U2 = set(range(0, L, q))
    V1 = direct({L*(P+3*H)*j for j in range(m)}, {0, 1})
    V2 = direct({L*(x+3*H*(m+i)) for i, x in enumerate(M)},
                {c*i for i in range(q)})
    V = V1 | V2
    assert len(V) == (q+2)*m
    assert 4*q*P*(len(V)*(len(U1)+len(U2)))**2 == T*(q+2)**4*m**2
    assert all(abs(x-y) >= T or (x-y) % q for x in V for y in V if x != y)
    bad = {s % T for s in range(2-q, q, 2)}
    assert all((x-y) % T not in bad for x in V for y in V if x != y)
    assert set(range(q)) == direct(set(range(0, q, 2)), {0, 1})
    for W in (V, {max(V)-x for x in V}):
        direct(U1, W)
        direct(U2, W)

    # Find an actual high coordinate with exactly one desired orientation.
    # All low digits in the interior share its high equation.
    from collections import Counter
    C = Counter((x-y) % P for x in M for y in M)
    forbidden = {(-x+e) % P for x in M for e in (-1, 0, 1)}
    forbidden.update((-x-y+e) % P for x in M for y in M for e in (-1, 0, 1))
    r = next(u for u in range(3*P, 4*P) if C[u % P] == 1 and u % P not in forbidden)
    # Enumerate every low pair, including all actual starts and endpoints.
    x0, i, j = next((x0, i, j) for x0 in M for i in range(m) for j in range(m)
                    if (M[i]-x0-P*j) % H == r)
    w1, w2 = L*(P+3*H)*j, L*(M[i]+3*H*(m+i))
    offset = w2-w1-L*x0
    positions = {}
    for sign in (1, -1):
        if sign == 1:
            X = {L*x0+w1+t for t in range(q)}
            Y = {w2+t+c*i for t in U2 for i in range(q)}
        else:
            X = {L*x0+max(V)-w2+t-c*i for t in range(0, q, 2) for i in range(q)}
            Y = {t+max(V)-w1-u for t in U2 for u in range(2)}
        for s in range(c*(q-1), L-q+1):
            pos = sorted(x for x in X if x+offset+s in Y)
            assert len(pos) == q
            if sign == 1:
                assert pos == sorted(X)
            positions[sign, s] = pos

    a = F(1, 4)
    def r(t):
        return 1 if t == 0 else a if abs(t) == 1 else 0

    n = 0
    for s in range(c*(q-1)+1, L-q):
        starts = [positions[-1, s+k] for k in (-1, 0, 1)]
        signs = [[1 if x in starts[1] else -1 for x in st] for st in starts]
        assert sum(signs[0]) == sum(signs[2]) == 0
        for k in range(3):
            for l in range(k, 3):
                cov = sum(signs[k][i]*signs[l][j]*r(y-x)*r(y-x+l-k)
                          for i, x in enumerate(starts[k])
                          for j, y in enumerate(starts[l]))
                assert cov == (q if k == l else q*a/2 if l-k == 1 else 0)
        n += 1
    print("q", q, "P", P, "m", m, "verified lag windows", n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check(4, (1, 2, 4), 7, 3)
    check(6, (1, 2, 4, 10), 13, 3)
    check(8, (1, 2, 4, 10), 13, 3)
    check(12, (1, 2, 4, 10), 13, 3)
