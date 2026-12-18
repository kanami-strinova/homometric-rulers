"""Exact signed-measure checks for a complete six-mark pair. Requires SymPy."""
import sympy as s
from math import comb, factorial
def test(A,B):
    p=len(A)
    D=11
    n=2
    e=lambda X,h: (h in X)+(D-h in X)
    h=next(t for t in range(1,D) if e(A,t)<e(B,t))
    eps=s.Rational(1,128)
    kappa=s.Rational(e(A,h)+e(B,h), 2 if 2*h==D else 4)
    E=lambda S,q:s.Matrix(p,p,lambda i,j:int(abs(S[i]-S[j])==q))
    H=lambda S:s.eye(p)-(1-kappa*eps**2)*E(S,D)+eps*E(S,h)
    assert H(A).is_positive_definite
    w=s.Matrix([1,0,0,0,0,1])
    v=w-eps*E(B,h)*w
    delta=-(v.T*H(B)*v)[0]/v.dot(v)
    assert delta>0
    # b may be any known upper bound on the largest eigenvalue.
    b=3
    # In this local toy target C=(A0-1)I and c=1. This keeps k small.
    A0=delta/b
    k=p+1
    u=A0/(12*k)
    signed=norm=0
    for j in range(k+1):
        x=u*j
        t=x/(b*(1-x))
        assert 3*t<A0<1 # ensures positive target and admissible true point
        det=(s.eye(p)+t*H(A)).det()
        a=(-1)**(k-j)*comb(k,j)*det
        signed+=a*(A0-t*delta)
        norm+=abs(a)
    bound=factorial(k)*(u/2)**k*(1-k*u)**p*(delta/b-p*A0/k)
    assert -signed/norm>=bound>0
    # Check the unmodified target C=0, c=1 at the first sufficient degree.
    # For n=2, D(x)=det(I-x(I-H_A/b))/(1-x)^p.
    degree=int(p*b/delta)+1
    x=s.Symbol('x')
    poly=s.Poly((s.eye(p)-x*(s.eye(p)-H(A)/b)).det(method="berkowitz"),x)
    def coefficient(r):
        return sum(poly.nth(i)*comb(degree-i+r-1,r-1) for i in range(p+1))
    d=coefficient(p)
    prev=coefficient(p+1)-d
    assert 0<degree*d<=p*prev and d-delta/b*prev<0
    print("direction from",A,"h",h,"exact sign verified at",k+1,
          "local points, unchanged Gaussian target coefficient negative at degree",degree)
A=[0,1,2,6,8,11]
B=[0,1,6,7,9,11]
test(A,B)
test(B,A)
