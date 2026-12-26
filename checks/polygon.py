"""Exact 12-vertex instance for Appendix B. No floating point arithmetic."""
from itertools import product
from fractions import Fraction as Q
import json
from pathlib import Path

def matrix(rows):
    return tuple(tuple(map(Q, r)) for r in rows)

def transpose(a):
    return tuple(zip(*a))

def mul(a,b):
    assert len(a[0]) == len(b)
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in transpose(b)) for r in a)

def plus(a,b,k=1):
    assert len(a)==len(b) and len(a[0])==len(b[0])
    return tuple(tuple(x+k*y for x,y in zip(r,s)) for r,s in zip(a,b))

def times(a,k):
    return tuple(tuple(x*k for x in r) for r in a)

def diag(*v):
    return matrix([[x if j==i else 0 for j in range(len(v))] for i,x in enumerate(v)])

def inverse(a):
    (x,y),(z,w)=a
    return times(matrix([[w,-y],[-z,x]]),1/(x*w-y*z))

def row(x,y):
    return matrix([[x,y]])

def block(*blocks):
    return tuple(sum(r,()) for r in zip(*blocks))

def lower_bound(A):
    # On t=1 and |x_i| <= 1, bound t' - |x'_1| - |x'_2| below.
    return 2*A[0][0]-sum(abs(x) for r in A for x in r)

def run(export=None):
    half=[(5,0),(4,3),(3,4),(0,5),(-3,4),(-4,3)]
    p=[transpose(row(x,y)) for x,y in half+[(-x,-y) for x,y in half]]
    n=len(p)
    # Incoming operations at vertices 1,2,...,11,0, in that order.
    data=[(1,0,(2,4),1,1),(-1,0,(2,),1,1),
          (1,0,(8,),2,Q(1,2)),(0,1,(8,),2,Q(1,2)),
          (0,-1,(8,),1,1),(-1,0,(8,),1,1)]*2
    data=[data[-1]]+data[:-1]
    A=[diag(2,Q(1,2)) if i in (3,9) else diag(1,1) for i in range(n)]
    eps=Q(1,2**24)
    zero=diag(0,0)
    offsets=[zero]
    basis=[]
    for h in range(1,n+1):
        i=h%n
        w=plus(p[i-1],p[i],-1)
        b=transpose(row(w[1][0],-w[0][0]))
        x,y,_,_,_=data[i]
        offsets.append(plus(offsets[-1],mul(b,row(x,y)),-eps))
        basis.append(block(w,b))
    assert offsets.pop()==zero
    basis=[basis[-1]]+basis[:-1]
    U=[matrix([[1,0,0]])+block(p[i],mul(offsets[i],A[i]))+
       block(transpose(row(0,0)),A[i]) for i in range(n)]
    P=[[] for i in range(n)]
    V=[[] for i in range(n)]
    bounds=[]
    identity=diag(1,1,1)
    for i,(x,y,options,a,mu) in enumerate(data):
        j=(i-1)%n
        d=row(x,y)
        gamma=mul(mul(d,A[j]),transpose(d))[0][0]
        assert mul(d,A[j])==times(d,gamma)
        assert mul(inverse(A[i]),A[j])==plus(diag(a,a),mul(transpose(d),d),mu-a)
        for E in options:
            c,s=Q(E*E+1,2*E),Q(E*E-1,2*E)
            assert Q(a,E)<mu<a*E
            C=mul(matrix([[a*c-1,a*s/(eps*gamma)],
                          [a*s*x,(a*c-mu)*x/(eps*gamma)],
                          [a*s*y,(a*c-mu)*y/(eps*gamma)]]),inverse(basis[i]))
            base=matrix([[1,0,0,0,0]])+block(matrix([[0]*3]*2),inverse(A[i]))
            V_i=plus(base,mul(C,block(times(p[i],-1),diag(1,1),times(offsets[i],-1))))
            P_i=mul(U[i],V_i)
            assert mul(V_i,U[i])==identity and mul(P_i,P_i)==P_i
            assert mul(V_i,U[j])==times(matrix([[c,s*x,s*y],[s*x,1+(c-1)*x*x,0],
                                                  [s*y,0,1+(c-1)*y*y]]),a)
            P[i].append(P_i)
            V[i].append(V_i)
            for k in range(n):
                if k in (i,j):
                    continue
                beta=mul(inverse(basis[i]),plus(p[k],p[i],-1))[1][0]
                assert beta>0
                bound=lower_bound(mul(V_i,U[k]))
                # Independently check the bound at the four corners of the larger square.
                J=mul(V_i,U[k])
                for a1,a2 in product((-1,1),repeat=2):
                    X=mul(J,transpose(matrix([[1,a1,a2]])))
                    assert X[0][0]-abs(X[1][0])-abs(X[2][0])>=bound>0
                bounds.append(bound)
    circuits=[]
    for skip1,skip2 in product(range(2),repeat=2):
        X=U[0]
        for h in range(1,n+1):
            i=h%n
            X=mul(P[i][{1:skip1,7:skip2}.get(i,0)],X)
        B=mul(V[0][0],X)
        E=2**(skip1+skip2)
        c,s=Q(E*E+1,2*E),Q(E*E-1,2*E)
        assert B==times(matrix([[c,s,0],[s,c,0],[0,0,1]]),16)
        circuits.append([B[0][0],B[0][1]])
    assert len(bounds)==140 and min(bounds)==Q(70367750127601,83886080)
    assert circuits==[[16,0],[20,12],[20,12],[34,30]]
    if export is not None:
        Path(export).write_text(json.dumps(dict(U=U,V=V,P=P,bounds=bounds),default=str,indent=2)+"\n")
    print("Polygon: vertices=%s projections=%s jumps=%s minimum=%s"%(n,sum(map(len,P)),len(bounds),min(bounds)))
    print("Circuit first pairs:",[[str(x) for x in r] for r in circuits])
    return min(bounds)

if __name__=="__main__":
    import sys
    run(*sys.argv[1:])

