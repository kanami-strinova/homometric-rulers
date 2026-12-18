# Count and geometry checks for bands.md. Uses helpers from v13/review-variable.py.
from array import array
from random import Random
from sys import byteorder
def coarse_test(H=2304, seed=17):
    K, t = 2, 32
    x = H//4
    es = [2*H//3 + 16*K*K*b for b in (1, 2)]
    forbidden = {u for e in es for u in (e, e+1)}
    special = {x} | {x+u for u in forbidden}
    forced = special | set(range(t)) | set(range(H-t, H))
    blocked = {H-1-v for e in es for v in range(e-3, e+3)}
    assert not blocked & forced
    # A greedy independent set gives a feasible finite configuration.
    # Its density is not used to estimate the asymptotic success probability.
    order = sorted(set(range(H)) - forced - blocked)
    Random(seed).shuffle(order)
    coarse = forced.copy()
    for v in order:
        if all(v-u not in coarse and v+u not in coarse for u in forbidden):
            coarse.add(v)
    for u in forbidden:
        assert {a for a in coarse if a+u in coarse} == {x}
    assert set(range((9*H+19)//20, 11*H//20+1)) <= coarse
    ordinary = sum(1 << a for a in coarse-special)
    for u in range(H):
        assert bool(ordinary & (ordinary >> u)) == (u not in forbidden)
    return H, x, es, coarse


def complete_low(U):
    s = int(U**0.5)+1
    R = set(range(s)) | set(range(0, U, s)) | {U-1}
    assert set(range(U)) <= {a-b for a in R for b in R}
    return R


def lag_table(S, d):
    # Exact integer convolution, no Fourier rounding. Each base-2^16 digit
    # holds at most |S|, so no carry reaches any neighboring coefficient.
    assert min(S) == 0 and max(S) == d-1 and len(S) < 65536
    v = bytearray(2*d)
    w = bytearray(2*d)
    for y in S:
        v[2*y] = w[2*(d-1-y)] = 1
    prod = int.from_bytes(v, "little")*int.from_bytes(w, "little")
    counts = array("H")
    assert counts.itemsize == 2
    counts.frombytes(prod.to_bytes(4*d, "little")[2*(d-1):2*(2*d-1)])
    if byteorder != "little":
        counts.byteswap()
    assert len(counts) == d and counts[0] == len(S)
    assert 2*sum(counts) - len(S) == len(S)**2
    return counts


def whole(data, U, M, rem):
    H, x, es, coarse = data
    assert 1 <= M <= U and 0 <= rem < 4*U
    d = 4*U*(H+1) + rem
    assert d//(4*U)-1 == H
    R = complete_low(U)
    special = {x: range(M), 0: range(U)}
    for e in es:
        special[x+e] = range(U)
        special[x+e+1] = range(U)
    P = set()
    for l in coarse:
        if l == H-1:
            tail = list(range(4*U*l, d-3, 4))
            tail[-1] = d-4
            P.update(tail)
        else:
            P.update(4*(U*l+b) for b in special.get(l, R))
    A = {p+a for p in P for a in (0, 1, 3)}
    B = {p+a for p in P for a in (0, 2, 3)}
    assert len(A) == len(B) == 3*len(P)
    assert A != B and A != {d-1-b for b in B}
    assert len(A) <= 3*(H*len(R) + (2*len(es)+4)*U + M + len(es))
    table = lag_table(A, d)
    assert table == lag_table(B, d)
    assert min(table) >= 1
    for e in es:
        start = 4*U*e
        assert list(table[start:start+4*U+1]) == [(2+(i%4==0))*M for i in range(4*U+1)]
        for S in (A, B):
            assert start > d//2
            for y in range(4*U*x,4*U*x+4*M,4):
                assert y in S and all(y+start+4*b in S for b in range(U+1))
            left = {a for a in S if a+start in S}
            assert left and all(4*U*x <= a < 4*U*x + 4*M for a in left)
    return d, len(A)



if __name__=='__main__':
    data=coarse_test()
    configs=[(4,1,0),(5,4,1),(6,6,2),(9,7,3),(11,3,18),(12,8,47),
             (14,6,10),(17,15,57),(18,16,70),(21,19,81)]
    total=0
    for case in configs:
        d,marks=whole(data,*case)
        print("U rho remainder d marks",*case,d,marks)
        total+=d
    print(len(configs),"exact nonmirror pairs,",total,"lag comparisons")
