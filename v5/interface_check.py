"""Independent, exact checks of the statistical interface. Requires SymPy 1.14."""
from itertools import combinations
from collections import defaultdict
import sympy as sp

def counts(S):
    return tuple(sum(x+h in S for x in S) for h in range(S[-1]+1))

def examples():
    # One representative per reflection orbit. Pick one pair per dimension.
    yield (0,1,3,5), (0,1,3,5)
    for d in range(8,17):
        pool = defaultdict(list)
        for k in range(d-1):
            for mid in combinations(range(1,d-1),k):
                S = (0,)+mid+(d-1,)
                if S > tuple(d-1-x for x in S[::-1]):
                    continue
                m = counts(S)
                if min(m):
                    pool[m].append(S)
        pairs = [pair for sets in pool.values() for pair in combinations(sets,2)]
        if pairs:
            yield pairs[0]
    yield (0,1,2,6,8,11),(0,1,6,7,9,11)

def check(S, a):
    d, k = S[-1]+1, len(S)
    m = counts(S)
    assert min(m)>0 and sum(m[1:])*2==k*(k-1)
    def c(t):
        return sp.S.One if not t else a if abs(t)==1 else sp.S.Zero
    cov = sp.Matrix(k,k,lambda i,j:c(S[i]-S[j]))
    inv = cov.inv()
    idx = [[(i,j) for i in range(k) for j in range(k) if abs(S[j]-S[i])==h]
           for h in range(d)]
    M = [sp.zeros(k) for h in range(d)]
    for h in range(d):
        for i,j in idx[h]:
            M[h][i,j] = 1
    dual = [inv*Mi*inv/2 for Mi in M]
    info = sp.Matrix([[sum(G[x,y] for x,y in pos) for G in dual] for pos in idx])
    cov_opt = info.inv()
    # Build the sign transformation and the ordered run pairs from scratch.
    sign = sp.diag(*[((-1)**x if a>0 else 1) for x in S])
    blocks = []
    for j,x in enumerate(S):
        if not j or S[j-1]+1!=x:
            blocks.append([])
        blocks[-1].append(j)
    neg = sign*cov*sign
    for i in range(k):
        for j in range(k):
            assert neg[i,j]==(1 if i==j else -abs(a) if abs(S[i]-S[j])==1 else 0)
    loss = 0
    for h in range(d):
        v = cov_opt[h,h]
        H = sum((dual[t]*cov_opt[t,h] for t in range(d)),sp.zeros(k))
        assert H==H.T and 2*(H*cov*H*cov).trace()==v and v>0
        T = ((-1)**h if a>0 else 1)*sign*H*sign
        for t in range(d):
            assert sum(H[i,j] for i,j in idx[t])==int(h==t)
            assert sum(T[i,j] for i,j in idx[t] if i<=j)==sp.Rational(int(h==t),2 if t else 1)
        total = 0
        for U in blocks:
            for V in blocks:
                P = T.extract(U,V)
                total += 2*(P.T*neg.extract(U,U)*P*neg.extract(V,V)).trace()
        assert total==v
        starts = [x for x in S if x+h in S]
        eq = sum(c(x-y)**2 + c(x-y+h)*c(x-y-h)
                 for x in starts for y in starts) / m[h]**2
        W = M[h]/len(idx[h])
        assert 2*(W*cov*W*cov).trace()==eq and v<=eq<=sp.Rational(8,m[h])
        loss += (2*(d-h) if h else d)*v
    return loss/d**2

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    cases = lags = 0
    seen = set()
    print('SymPy',sp.__version__,'exact rational arithmetic')
    for A,B in examples():
        if (A,B) in seen:
            continue
        seen.add((A,B))
        assert counts(A)==counts(B)
        d = A[-1]+1
        rows = []
        for a in [sp.S.Zero,sp.Rational(1,3),sp.Rational(1,2)]:
            values = []
            for S in (A,B):
                val = check(S,a)
                cases += 1
                if a:
                    assert check(S,-a)==val
                    cases += 1
                values.append(val)
                lags += d*(2 if a else 1)
            r = values[0]/values[1]
            if not a:
                assert r==1
            if a==sp.Rational(1,2):
                rows.append(str(r))
        print('A',A,'B',B,'F_A/F_B at |a|=1/2:',*rows)
    print('PASS',len(seen),'pair cases (including control),',cases,
          'design/parameter evaluations,',lags,'lag checks including lag zero.')
