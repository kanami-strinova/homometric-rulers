"""Exact finite checks of the two Littlewood–Richardson steps in shape.md.

The character routine removes one cycle from the alternant exponents (Frobenius
character formula). The LR coefficient is then the scalar product on S_a x S_b.
Run with normal Python (assertions enabled). No third-party dependencies.
"""
from math import factorial as fact, prod, comb
from itertools import zip_longest
from collections import Counter
from functools import cache


@cache
def partitions(k,m=99):
    if not k:
        return ((),)
    return tuple((i,)+p for i in range(min(k,m),0,-1) for p in partitions(k-i,i))


@cache
def char(shape, cycles):
    """χ_shape(cycles) by removing one power sum and sorting exponents."""
    if not cycles:
        return 1
    r = len(shape)
    exps = [x+r-i-1 for i,x in enumerate(shape)]
    result = 0
    for j,a in enumerate(exps):
        v = a-cycles[0]
        if v<0 or v in exps:
            continue
        m = sum(1 for b in exps[j+1:] if b>v)
        sortexp = sorted(exps[:j]+[v]+exps[j+1:], reverse=True)
        young = tuple(b-r+i+1 for i,b in enumerate(sortexp) if b>r-i-1)
        result += (-1)**m*char(young,cycles[1:])
    return result


@cache
def weighted(shape):
    """Class size times character, excluding zeros."""
    size = sum(shape)
    return [(c, fact(size)//prod(k**h*fact(h) for k,h in Counter(c).items())*char(shape,c)) for c in partitions(size) if char(shape,c)]


@cache
def merge(c1,c2):
    return tuple(sorted(c1+c2, reverse=True))


def lr(a,b,x):
    """Multiplicity of a ⊗ b in x restricted to the two subgroups."""
    den = fact(sum(a))*fact(sum(b))
    num = sum(w*v*char(x,merge(c,d)) for c,w in weighted(a) for d,v in weighted(b))
    assert not num%den and num>=0
    return num//den


def dominates(a,b):
    return sum(a)==sum(b) and all(sum(a[:r])>=sum(b[:r]) for r in range(1,len(b)+1))


def contains(a,b):
    return len(a)>=len(b) and all(i>=j for i,j in zip(a,b))


def P(n,shape):
    return prod(prod(range(n,n+t)) for t in shape)


def chk(a,b,x):
    y=tuple(i+j for i,j in zip_longest(a,b,fillvalue=0))
    assert dominates(y,x) and contains(x,a) and contains(x,b)
    return y


def diag():
    count=0
    nz=0
    maxv=0
    for k in range(1,11):
        for a in partitions(k):
            for rho in partitions(k):
                x=tuple(2*r for r in rho)
                count+=1
                multiplicity=lr(a,a,x)
                if multiplicity:
                    nz+=1
                    maxv=max(maxv,multiplicity)
                    chk(a,a,x)
                    assert len(a)<=len(rho) and dominates(a,rho)
                    for n in [len(rho),len(rho)+4,2*k]:
                        assert P(n,rho)<=P(n,a)
    print('diagonal',count,nz,maxv)


def contraction():
    cnt=0
    nz=0
    for k in range(12):
        for ell in range(k+1):
            for a in partitions(ell):
                for b in partitions(k-ell):
                    tot=0
                    for x in partitions(k):
                        v=lr(a,b,x)
                        cnt+=1
                        if v:
                            tot+=v*char(x,(1,)*k)
                            nz+=1
                            y=chk(a,b,x)
                            m=b[0] if b else 0
                            n0=max(4*m+1,(len(x)+1)//2)
                            for n in [n0,n0+1,n0*2]:
                                rhs=prod(prod(range(4*n-i,4*n-i+t)) for i,t in enumerate(a))
                                assert P(n,x)<=P(n,y)<=(n+m)**(k-ell)*P(n+m,a)<=(n+m)**(k-ell)*rhs
                    assert tot==comb(k,ell)*char(a,(1,)*ell)*char(b,(1,)*(k-ell))
    print('groups',cnt,nz)


if __name__ == "__main__":
    diag()
    contraction()
