"""Exact algebraic checks in sections 2-6 and 8-9. Run with Python and SymPy."""
from itertools import combinations,product
from sympy import (Matrix, eye, ones, zeros, Rational as Q, symbols, factor, simplify, diag,
                   sin,cos,exp,expand,Poly,kronecker_product,pi)

def graph():
    # An indefinite symmetric example uses no positivity of M.
    a,b,y,t=symbols("a b y t")
    z=Matrix(symbols("z:3"))
    p=Matrix(symbols("p:3"))
    m=Matrix([[1,-2,0],[-2,1,1],[0,1,3]])
    q=(z.T*m*z)[0]
    zd=-a*z+p*y
    yd=(p.T*m*z)[0]-b*y
    assert expand(2*y*yd-2*(z.T*m*zd)[0]+2*b*(y*y-q)-2*(a-b)*q)==0
    w=(-a*eye(3)).row_join(m*p).col_join(p.T.row_join(Matrix([[-b]])))
    assert factor((t*eye(4)-w).det()-(t+a)**2*((t+a)*(t+b)-(p.T*m*p)[0]))==0
    # Graph lists: all labelled simple graphs of order 4, all independent sets of size >=2.
    pairs=list(combinations(range(4),2))
    certificates=0
    for edges in product((0,1),repeat=len(pairs)):
        M=eye(4)
        for (i,j),e in zip(pairs,edges):
            M[i,j]=M[j,i]=e
        for r in range(2,5):
            for subset in combinations(range(4),r):
                if any(M[i,j] for i,j in combinations(subset,2)):
                    continue
                p=Matrix([Q(int(i in subset),r) for i in range(4)])
                b=Q(1,r-1)
                c=(b-Q(1,r))/2
                d=(M*p+c*ones(4,1)).col_join(ones(1,1))
                A=(-eye(4)).row_join(M*p).col_join(p.T.row_join(Matrix([[-b]])))
                assert A*d==-c*ones(5,1) and 0<min(d)<=max(d)<=Q(5,4)
                T=c/8
                assert T/r==Q(1,16*r*r*(r-1))
                assert Q(5,2)*T**2/(1-2*T)<c*T
                certificates+=1
    print("Graph: symbolic determinant and comparison identity; 64 graphs, %d witnesses."%certificates)

def constant():
    t,u,v=symbols("t u v")
    F=(u-v)**6-3*(u-v)**2*t**4+t**6
    K=max(abs(c) for c in Poly(F,t,u,v).coeffs())+1
    G=Poly((t+u+v)**6+F/K,t,u,v)
    assert len(G.terms())==28 and all(c>0 for c in G.coeffs())
    # Build and propagate through a sparse directed graph with one shared vertex.
    A=[]
    for i,(expnt,c) in enumerate(G.terms()):
        labels=[var for j,var in zip(expnt,(t,u,v)) for _ in range(j)]
        path=[0]+list(range(5*i+1,5*i+6))+[0]
        A.extend((a,b,x*(c if h==0 else 1)) for h,(a,b,x) in
                 enumerate(zip(path,path[1:],labels)))
    x={0:1}
    for _ in range(6):
        nxt={}
        for i,j,k in A:
            if i in x:
                nxt[j]=nxt.get(j,0)+x[i]*k
        x=nxt
    assert set(x)=={0} and expand(x[0]-G.as_expr())==0
    print("Static test: 28 positive degree-six terms, 141 vertices and exact 6-step propagation.")

def scalar():
    p,t=symbols("p t", real=True)
    D=Matrix([[0,0,0],[0,-4,-1],[0,1,-4]])
    u=Matrix([1,Q(1,4),0])
    f=Matrix([[1,0,Q(1,4)]])
    S=Matrix([[1,1,0],[1,0,1],[1,-1,-1]])
    assert S*D*S.inv()==Matrix([[-7,2,5],[6,-9,3],[1,7,-8]])/3
    assert S*(u*f-eye(3))*S.inv()==Matrix([[-11,10,5],[4,-8,4],[3,6,-13]])/16
    assert min(S*u)>0 and min(f*S.inv())>0
    X=diag(1,exp(-4*t)*Matrix([[cos(t),-sin(t)],[sin(t),cos(t)]]))
    assert X.subs(t,0)==eye(3) and simplify(X.diff(t)-D*X)==zeros(3)
    g=(f*X*u)[0]
    assert g==1+exp(-4*t)*sin(t)/16 and g.subs(t,pi)==1 and g.subs(t,3*pi/2)<1
    assert factor(p*(f*(p*eye(3)-(1-p)*D).inv()*u)[0]-1-
                  p*(1-p)/(16*((p+4*(1-p))**2+(1-p)**2)))==0
    # The extra s factor and real trigonometric representation.
    N=Matrix([[0,1],[0,0]])
    J=Matrix([[0,-1],[1,0]])
    R=Matrix([[cos(t),-sin(t)],[sin(t),cos(t)]])
    s=symbols("s")
    L1=kronecker_product(N,eye(2),eye(2))
    L2=kronecker_product(eye(2),J,eye(2))+kronecker_product(eye(2),eye(2),J)
    Y=kronecker_product(eye(2)+s*N,R,R)
    assert L1*L2==L2*L1
    assert Y.diff(s)==L1*Y and simplify(Y.diff(t)-L2*Y)==zeros(8)
    assert Y[3,4]==s*sin(t)**2
    print("Scalar: both physical matrices, eigenvalue test, exact gain and two commuting times.")

def lorentz():
    G,E=symbols("G E",positive=True)
    c=(E+1/E)/2
    s=(E-1/E)/2
    H1=Matrix([[c,s,0],[s,c,0],[0,0,1]])
    H2=Matrix([[c,0,s],[0,1,0],[s,0,c]])
    assert simplify(H1.inv()*H2.inv()*(G*H2)*(G*H1))==G**2*eye(3)
    D,delta,x,y,h=symbols("D delta x y h",positive=True)
    A=diag(1,D)
    X=Matrix([[x,h],[h,y]])
    assert A*X*A.T/D==Matrix([[x/D,h],[h,y*D]])
    M=Matrix([[1,2*(1-D)],[0,D]])
    B=Matrix([[1,-2],[0,1]])
    assert M*B==B*A
    for j in (0,1):
        form=x**2-2*delta*x*y+j*Q(3,4)*delta**2*y**2
        assert factor(form.subs(x,delta*y))==(j*Q(3,4)-1)*delta**2*y**2
        coeffs=Poly(form.subs(x,x-2*y),x,y).coeffs()
        assert len(coeffs)==3 and all(c.is_nonzero for c in coeffs)
    print("Symmetric squares: gain block, diagonal action, both sign evaluations and eigenbasis.")

if __name__=="__main__":
    graph()
    constant()
    scalar()
    lorentz()

