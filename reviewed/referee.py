"""v18 referee tests. Pure Python, all inequalities tested exactly."""
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import combinations
from math import comb

q = 128
U = 16*q*q               # all H entries are in units 1/U
eps2over16 = F(1, U)

def det(M):
    """Bareiss elimination. Positive leading minors until last pivot required."""
    M = [r[:] for r in M]
    div = 1
    for k in range(len(M)-1):
        a = M[k][k]
        assert a > 0
        for i in range(k+1, len(M)):
            for j in range(k+1,len(M)):
                z = a*M[i][j]-M[i][k]*M[k][j]
                assert z % div == 0
                M[i][j] = z//div
        div = a
    return M[-1][-1]

def matrix(S,h,k4,shift=0):
    D = S[-1]
    def entry(d):
        if d==0: return U+shift
        if d==D: return -U+4*k4
        if d==h: return 16*q
        return 0
    return [[entry(abs(i-j)) for j in S] for i in S]

def delta_ray(S,h,k4):
    D = S[-1]
    v = [q*int(i in (0,D))-int(i==h)-int(i==D-h) for i in S]
    M = matrix(S,h,k4)
    return F(-sum(a*b*v[j] for a,r in zip(v,M) for j,b in enumerate(r)),
             U*sum(a*a for a in v))

def lag(a):
    return tuple(sorted(j-i for i,j in combinations(a,2)))

def check_forward(A,B,h,k4):
    p = len(A)
    HA = matrix(A,h,k4)
    delta = delta_ray(B,h,k4)
    assert delta > eps2over16
    # n=2, b=3, c=1, center I, C=(A0-1)I. Estimated k deliberately small.
    b = 3
    A0 = eps2over16/(b*p)
    u = A0/8
    k = 3
    assert k > p*A0*b/delta
    gamma = W = F(0)
    for j in range(k+1):
        x = u*j
        t = x/(b*(1-x))
        assert 3*t < A0  # both full parameter and target are positive definite
        den = t.denominator * U
        M = [[m*t.numerator+den*(i==l) for l,m in enumerate(r)] for i,r in enumerate(HA)]
        a = (-1)**(k-j)*comb(k,j)*F(det(M),den**p)
        W += abs(a)
        gamma -= a*(A0-t*delta)
    assert gamma/W >= 6*(u/2)**3*(1-k*u)**p*(delta/b-p*A0/k)>0
    L = 3*A0*A0*W/(2*gamma)
    assert W*3*A0*A0/(4*L) == gamma/2

def run(max_d=17):
    stats = Counter()
    for D in range(2,max_d+1):
        groups = defaultdict(list)
        for bits in range(1<<(D-1)):
            S = (0,)+tuple(i for i in range(1,D) if bits & (1<<(i-1)))+(D,)
            if S > tuple(D-i for i in reversed(S)): continue
            stats["representatives"] += 1
            groups[lag(S)].append(S)
        for lagset,group in groups.items():
            for A,B in combinations(group,2):
                stats["pairs"] += 1
                stats["complete"] += len(set(lagset)) == D
                for X,Y in ((A,B),(B,A)):
                    cnt = 0
                    for h in range(1,D):
                        def s2(S):
                            return (int(h in S)+int(D-h in S))*(1+int(2*h==D))
                        if s2(X) >= s2(Y): continue
                        k4 = s2(X)+s2(Y)
                        assert det(matrix(X,h,k4,-1))>0
                        assert det(matrix(Y,h,k4,+1))<0
                        # Optional stronger uniform separation from upper side
                        H = matrix(X,h,k4)
                        assert det([[(2*U-1)*(i==j)-m for j,m in enumerate(r)] for i,r in enumerate(H)])>0
                        check_forward(X,Y,h,k4)
                        stats["center"] += 2*h==D
                        stats["directions"] += 1
                        cnt += 1
                    assert cnt > 0
    print(dict(stats))
if __name__ == "__main__": run()
