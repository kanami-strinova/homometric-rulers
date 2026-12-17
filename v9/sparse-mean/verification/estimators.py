"""Coordinate estimators and exact rate functions from the sparse mean manuscript.
NumPy >=1.24. Rows are independent observations, columns are coordinates.
The scalar returned by rate_scale is a rate proxy, not a minimax constant.
"""
from math import log, log1p, exp, expm1, ceil, inf
import numpy as np

def rate_scale(n,p,s,nu=2.,model="moment"):
    if n<1 or not 1<=s<=p or nu<2 or model not in {"moment","tail","gaussian"}:
        raise ValueError("Invalid dimensions, order or model")
    u=log1p(p/s)/n
    if model=="gaussian":
        return u
    if nu==inf:
        if model=="tail":
            raise ValueError("The tail result is for finite orders")
        return min(1.,u)
    return expm1(2*u/nu)

def estimate(samples,s,nu=2.,model="moment"):
    """s=k for k-sparsity. For a ball use estimate_ball. Unit marginal variance bound."""
    y=np.asarray(samples,dtype=float)
    if y.ndim!=2 or not np.isfinite(y).all():
        raise ValueError("A finite two-dimensional array is required")
    n,p=y.shape
    rate_scale(n,p,s,nu,model)
    L=log1p(p/s)
    V=y.mean(axis=0)
    if model=="gaussian":
        h=4*(L/n)**.5
    elif L<n/64:
        groups=ceil(16*L)
        b=n//groups
        w=y[:groups*b].reshape(groups,b,p).mean(axis=1)
        V=np.partition(w,groups//2,axis=0)[groups//2]
        h=4*(2*groups/n)**.5
    elif model=="tail":
        lam=32*exp(L/(nu*n))
        if n==1:
            return np.where(abs(V)>=lam,V,0.)
        active=abs(V)>=lam
        j=np.floor(np.log2(np.maximum(abs(V)/lam,1.)))
        v=lam*np.exp2(j)
        count=(abs(y)>=v/4).sum(axis=0)
        keep=count>=n*(1-j*log(2)/(4*np.log(v/8)))
        return np.where(active & keep,V,0.)
    elif nu==inf:
        return np.where(abs(y[0])>2,y[0],0.)
    else:
        ll=log(9.)+2*L/(nu*n)  # log(lambda^2)
        if n==1:
            return np.where(abs(V)>expm1(ll)**.5,V,0.)
        with np.errstate(divide="ignore"):
            score=np.logaddexp(0.,2*np.log(abs(y))).sum(axis=0)
            penalty=n*ll+np.maximum(0.,2*np.log(abs(V))-ll)
        return np.where(score>penalty,V,0.)
    return np.sign(V)*np.maximum(abs(V)-2*h,0.)

def estimate_ball(samples,t,S,nu=2.,model="moment"):
    """Select s from the known ball parameters and apply the corresponding rule."""
    y=np.asarray(samples,dtype=float)
    n,p=y.shape
    if not (S>0 and 0<t<=2):
        raise ValueError("Positive radius and 0<t<=2 required")
    for s in range(p,0,-1):
        if log(s)+.5*t*log(rate_scale(n,p,s,nu,model))<=t*log(S):
            return y.mean(axis=0) if s==p else estimate(y,s,nu,model)
    return np.zeros(p)
