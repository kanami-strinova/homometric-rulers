"""Ordinary integer checks for the directed blocks in Section 3.

No array indexing wraps the original point positions. We reduce directed
differences modulo T only when assigning a residue. We test every such
pair in both signs, partition the clean residues by high solutions, and
recover the actual integer positions independently of the carry formulas.
"""
from collections import defaultdict
from itertools import product
from math import gcd


def direct(A, B):
    result = {x+y for x in A for y in B}
    assert len(result) == len(A)*len(B)
    return result


def run(digits, p, z, q, c, reverse=False):
    assert gcd(q, c) == 1
    P = p**z
    M = sorted((sum(d*p**i for i, d in enumerate(a))
                for a in product(digits, repeat=z)), reverse=reverse)
    m = len(M)
    assert m > 4*(c+1) and 0 < min(M) <= max(M) < P
    L, H, T = q*m, m*P, q*m*m*P
    U1, U2 = {L*x for x in M}, set(range(0, L, q))
    bases1 = [L*(P+3*H)*j for j in range(m)]
    bases2 = [L*(x+3*H*(m+i)) for i, x in enumerate(M)]
    assert bases2[0]-bases1[-1] == L*(2*H+P+M[0])
    groups = [[y+t for t in range(q)] for y in bases1]
    groups += [[y+c*t for t in range(q)] for y in bases2]
    assert all(min(g2)-max(g1)>2*T for g1, g2 in zip(groups, groups[1:]))
    V1, V2 = map(set, (sum(groups[:m], []), sum(groups[m:], [])))
    V = V1 | V2
    v = max(V)
    assert set(range(q)) <= V and len({x % T for x in V}) == len(V) == 2*m*q
    assert all((x-y) % q or abs(x-y) >= T for x in V for y in V if x != y)
    assert (len(V)*(len(U1)+len(U2)))**2 * P == T*16*q*m*m

    count = [0]*T
    for x in direct(U1, V):
        for y in direct(U2, V):
            count[(y-x) % T] += 1
    assert min(count) >= q
    reflected = {v-x for x in V}
    minus = [0]*T
    for x in direct(U1, reflected):
        for y in direct(U2, reflected):
            minus[(y-x) % T] += 1
    assert count == minus

    # Exclude all residues that really receive a different orientation.
    contaminated = set()
    for Vx, Vy in ((V1,V1), (V2,V1), (V2,V2)):
        X, Y = direct(U1,Vx), direct(U2,Vy)
        for x in X:
            contaminated.update((y-x)%T for y in Y)
    solutions = defaultdict(list)
    for x0 in M:
        for i, xi in enumerate(M):
            for j in range(m):
                solutions[(xi-x0-P*j)%H].append((x0,i,j))
    assert len(solutions) == H
    assert sum(len(t)>1 for t in solutions.values()) <= (m*m-P)*m
    checked = single = multi = 0
    for r, triples in solutions.items():
        for s in range(c*(q-1),L-q+1):
            residue = L*r+s
            if residue in contaminated:
                continue
            assert count[residue] == q*len(triples)
            checked += 1
            single += int(len(triples)==1)
            multi += int(len(triples)>1)
            for x0, i, j in triples:
                pairs = []
                for t in range(q):
                    # Find the low offset by enumeration, with no carry rule.
                    low = [a for a in range(q) if (s+t-c*a)%q==0]
                    assert len(low)==1
                    a = low[0]
                    x = L*x0+bases1[j]+t
                    u2 = s+t-c*a
                    assert u2 in U2
                    y = u2+bases2[i]+c*a
                    xm = L*x0+v-bases2[i]-c*a
                    ym = u2+v-bases1[j]-t
                    assert (y-x)%T == residue and y-x == ym-xm
                    assert xm%L == (v-c*a)%L
                    pairs.append((x, xm, y-x))
                assert len({d for _,_,d in pairs})==1
                for idx, step in ((0,1),(1,c)):
                    starts = sorted(a[idx] for a in pairs)
                    assert all(y-x==step for x,y in zip(starts,starts[1:]))
    assert single and multi and checked == single+multi
    print(f'P={P} m={m} q={q} c={c} reverse={reverse} period={T} '
          f'clean={checked} unique={single} multiple={multi}',flush=True)
    return checked, single, multi


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    rows = [run((1,2,4,10),13,2,3,2),
            run((1,2,4,10),13,2,5,2,True),
            run((1,2,4),7,3,2,3,True)]
    print("Total clean, unique, multiple:",*(sum(v) for v in zip(*rows)))
