"""Local finite checks of the uniform MA(1) bounds, using exact arithmetic."""
from fractions import Fraction as F
from check_green import inverse

def check_precision():
    count = n = 0
    for d in range(3, 10):
        for mask in range(1 << (d-2)):
            S = [0] + [i for i in range(1, d-1) if mask & (1 << (i-1))] + [d-1]
            pairs = [[] for h in range(d)]
            for i,x in enumerate(S):
                for j,y in enumerate(S):
                    pairs[abs(x-y)].append((i,j))
            if not all(pairs):
                continue
            n += 1
            for delta in (F(1), F(3,5), F(1,4), F(1,81), F(1,10000)):
                cov = [[F(x==y)-(1-delta)*F(abs(x-y)==1,2) for x in S] for y in S]
                K = inverse(cov)
                for row in K:
                    assert min(row) >= 0 and sum(row)*delta <= 1
                    assert max(row)**2 * (1-(1-delta)**2) <= 1
                for h,L in enumerate(pairs):
                    mh = len(L) if not h else len(L)//2
                    info = sum(K[i][u]*K[j][v] for i,j in L for u,v in L)/2
                    assert 0 < info and info**2 * delta**3 <= 4*mh**2
                    count += 1
    print("Complete rulers of dimension 3..9:", n)
    print("Information-diagonal checks including the variance:", count)

def check_filters():
    count=0
    for M in range(10,211,10):
        w=M//4
        b=[1-F(abs(i),w) for i in range(-w+1,w)]
        B=sum(v*v for v in b)
        for delta in (F(0), F(1,2*M*M), F(1,M*M)):
            variance=B-(1-delta)*sum(u*v for u,v in zip(b,b[1:]))
            assert variance==(1-delta)/w+delta*B
            assert variance**2 * M**4 <= 2500 * B**2
            count+=1
    print("Near-boundary two-run filter variance checks:",count)

if __name__=="__main__":
    check_precision()
    check_filters()
