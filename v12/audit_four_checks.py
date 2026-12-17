"""Independent finite checks for v11/four-regimes.tex. Python 3.10+, stdlib only.

The geometry is rescaled. Neither these frequency choices nor the sample counts
are tests of the asymptotic existence statement or of statistical optimality.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random


def mask(points, d):
    a = bytearray((d + 7) // 8)
    for x in points:
        assert 0 <= x < d
        a[x >> 3] |= 1 << (x & 7)
    return int.from_bytes(a, "little")


def counts(s, d):
    return tuple((s & (s >> h)).bit_count() for h in range(d))


def all_starts(last, x=0, r=1):
    if x == last:
        yield r
    else:
        for i in range(x+4, last+1):
            yield from all_starts(last, i, r | 1 << i)


def reverse(s, d):
    return int(format(s, f"0{d}b")[::-1], 2)


def homometry(max_d=22):
    checked = families = members = nontrivial = 0
    for d in range(4, max_d+1):
        direct = {r | r<<1 | r<<3 for r in all_starts(d-4)}
        allowed = direct | {reverse(s,d) for s in direct}
        expected = {counts(s,d) for s in direct}
        seen = Counter()
        for body in range(1 << (d-2)):
            checked += 1
            s = 1 | body<<1 | 1<<(d-1)
            if s.bit_count() % 3:
                continue
            m = counts(s,d)
            if m in expected:
                assert s in allowed
                assert not (s & s>>1 & s>>2 & s>>3)
                seen[m] += 1
        assert sum(seen.values()) == len(allowed)
        assert seen.keys() == expected
        families += len(seen)
        members += sum(seen.values())
        nontrivial += sum(n>2 for n in seen.values())
    print(f"d=4..{max_d}: {checked} endpoint sets, {families} factor families,"
          f" {members} members, {nontrivial} families of size >2.")


def geometry(W, freq, Q_over_B, t, seed):
    B, K = 64*W, len(freq)
    Q = Q_over_B*B
    d, D, x = 6*Q, 4*Q, 3*Q//2
    assert t%4 == 0 and 0<t<B*8 and 4*t < Q
    E = {D+3+16*b for b in freq}
    H = {e+j for j in range(-3,4) for e in E}
    forb = H | {1,2,3}
    domain = (1 << (d-3))-1
    def nbr(a):
        b = 0
        for h in forb:
            b |= (a<<h) | (a>>h)
        return b & domain
    U0 = mask((i for l,r in [(0,Q-4*B),(2*Q+4*B,4*Q-4*B),(5*Q+4*B,d)]
                  for i in range(l,r)),d)
    U = U0 & mask(range(0,d,4),d)
    F = mask([*range(0,t,4),*range(d-t,d,4),x,*(x+e-3 for e in E)],d)
    assert not (U & nbr(U))
    assert (F & ~U) == 1<<x
    assert not (F & ~domain)
    assert (U & nbr(F)).bit_count() <= 6+14*K
    eligible = domain & ~(F|nbr(F))
    for u in range(D-32*B-3,D+32*B+4):
        if u not in H:
            assert (eligible & eligible>>u).bit_count() >= d//8
    rng = Random(seed)
    V = mask((i for i in range(d-3) if rng.randrange(20*K)==0),d) & ~(F|nbr(F))
    R = F | (((U & ~nbr(F)) | V) & ~nbr(V))
    A, C = R | R<<1 | R<<3, R | R<<2 | R<<3
    assert A != C and reverse(A,d) != C
    assert A.bit_count()==C.bit_count()==3*R.bit_count()
    rr, aa, cc = counts(R,d), counts(A,d), counts(C,d)
    assert aa==cc and min(aa)>0
    assert all(rr[h]==int(h+3 in E) for h in forb)
    for e in E:
        assert A & (A>>e) == C & (C>>e) == 1<<x
    for h in range(d):
        assert aa[h]==3*rr[h]+sum(rr[abs(h+j)] for j in (-3,-2,-1,1,2,3) if h+j<d)
        if abs(h-D) <= 32*B:
            if h not in E:
                assert h-3 not in H or h+3 not in H
            continue
        u = (h//4)*4
        if d-h<=t:
            assert (F & F>>u).bit_count()==(d-u)//4
        if h%4:
            continue
        raw = (U0 & U0>>u).bit_count()
        assert raw == 4*(U & U>>u).bit_count()
        if 2*u<=3*Q:
            guaranteed = 2*Q-8*B-u
        elif u<D:
            guaranteed = min(Q-4*B,2*Q-8*B,u-Q-8*B,D-4*B-u)
        else:
            guaranteed = min(Q-4*B,u-D-8*B,d-u)
        assert raw>=guaranteed>0
        assert 16*guaranteed>=min(d-u,abs(u-D))
    near = min(aa[h] for h in range(D-32*B,D+32*B+1) if h not in E)
    print(f"Scaled geometry W={W}, freq={freq}, d={d}, |R|={R.bit_count()},"
          f" |S|={A.bit_count()}, min nonexceptional near multiplicity={near}.")


def budget():
    checks = 0
    for d in range(2,10):
        w = [d]+[2*(d-i) for i in range(1,d)]
        for body in range(1<<(d-2)):
            m = counts(1 | body<<1 | 1<<(d-1),d)
            if not all(m):
                continue
            for u in (Fraction(1,7), Fraction(1), Fraction(5,2), Fraction(d)):
                left, val = u, 0
                for a,b in sorted(zip(w,m),reverse=True):
                    take = min(left,Fraction(1,b))
                    left -= take
                    val += a*take
                dual = min(s*u+sum(Fraction(max(a-s,0),b) for a,b in zip(w,m))
                          for s in [0]+w)
                assert val==dual
                checks += 1
    print(f"Budget: {checks} exact rational primal/dual comparisons.")


def bad_edges():
    checks = 0
    for k in range(1,7):
        for size in range((1<<k)//16+1):
            for bad in combinations(range(1<<k),size):
                for i in range(k):
                    spoiled = {v & ~(1<<i) for v in bad}
                    assert 8*len(spoiled) <= (1<<(k-1))
                    checks += 1
    print(f"Sign cube: {checks} bad-set/direction pairs, good edge ratio >= 7/8.")


if __name__ == "__main__":
    homometry()
    geometry(2,(1,2),160,256,8513)
    geometry(4,(1,4),96,128,8514)
    budget()
    bad_edges()
