"""Finite exact replay of the two transfers, scans and four rational changes of chart."""
from itertools import combinations
from fractions import Fraction as Q
from collections import Counter
from polygon import mul, diag, matrix, inverse

def steps(word):
    x=w=0
    prefixes=[(x,w)]
    for ch in word:
        a,b={"U":(-1,1),"V":(2,-1)}[ch]
        x+=a
        w+=b
        prefixes.append((x,w))
    return x,w,min(i for i,j in prefixes),min(j for i,j in prefixes)

def transfers():
    left,right="UVUVUUU","VUVUVUV"
    assert steps(left)==(-1,3,-1,0)
    assert steps(right)==(5,-1,0,-1)
    for d,r,gain in ((1,19,110),(1,30,165),(2,5,Q(55,2)),(3,2,Q(55,3)),(1,8,55)):
        word=left+(right+left*5)*r+left*(14*d-1)
        assert steps(word)==(-14*d,14*(3*d+r),-14*d,0)
        assert steps(word+right*(14*(3*d+r)))[:2]==(14*d*(gain-1),0)
    print("Transfers: both prefixes and five complete groups agree.")

# Polynomials as sparse exponent:coefficient dictionaries. Values are N/Q for tau.
# Q always has constant term one. Keeping the rational functions unexpanded
# allows exact digit tests without choosing an arbitrary truncation order.
def add(a,b,mul_b=1):
    c=a.copy()
    for j,v in b.items():
        c[j]=c.get(j,0)+mul_b*v
        if not c[j]:
            del c[j]
    return c

def shift(a,s):
    c={i+s:v for i,v in a.items()}
    assert min(c,default=0)>=0
    return c

def change(F,j):
    N,B=F
    return N,add(B,N,j)

def code(n):
    return {n:1},{0:1,n:-1}

def zeros(F,r):
    N,B=F
    assert 0<r<min(N)
    return shift(N,-r),B

def scan(F):
    N,B=F
    assert B[0]==1
    s=min(N)
    assert s>=1
    digit=N[s]
    assert 0<abs(digit)<=3
    return s,digit,(add(shift(N,-s),B,-digit),B)

def leading_terms(n,b,count):
    F=change(zeros(code(n),b),-1)
    t=0
    result=[]
    for i in range(count):
        s,e,F=scan(F)
        t+=s
        result.append((t,e))
    return result

def split(n,k,b):
    F=change(zeros(code(n),b),-1)
    for i in range(k):
        _,e,F=scan(F)
        if e!=1:
            return "early",None
    _,e,F=scan(change(F,1))
    if e!=2:
        return "missing",None
    _,e,F=scan(({r:-c for r,c in F[0].items()},F[1]))
    if e!=1:
        return e,None
    return "pass",F

def recover(F,m,guesses):
    for r in guesses:
        F=change(zeros(F,min(F[0])-r),1)
    _,e,F=scan(F)
    assert e==-1
    F=change(F,-2)
    for i in range(m):
        _,e,F=scan(F)
        if e!=1:
            return None
    return F

def replay():
    counts=Counter()
    for n in range(1,73):
        length,e,F=scan(code(n))
        assert (length,e,F)==(n,1,code(n))
        N,B=code(n)
        assert scan((N,add(add(B,N),shift(N,1),-1)))==(n,1,code(n+1))
    for n in range(13,73):
        for k in (3,4):
            if n%k:
                continue
            for b in range(1,n):
                l=n-b
                key,F=split(n,k,b)
                counts[key]+=1
                assert (F is not None)==(k*l==n)
                if k==4 and b<l:
                    assert key==(3 if 2*b<l else 2 if 2*b==l else -1)
                if F is None:
                    continue
                m=k-1
                assert F==({m*l:-1},{i*l:1 for i in range(m+1)})
                for guesses in combinations(range(1,m*l),m-1):
                    result=recover(F,m,guesses[::-1])
                    if guesses==tuple(range(l,m*l,l)):
                        assert result==code(m*l)
                        counts["recovered"]+=1
                    else:
                        assert result is None
                        counts["rejected"]+=1
    assert leading_terms(16,4,5)==[(12,1),(24,1),(28,1),(36,1),(40,2)]
    assert split(16,4,4)[0]==3
    for i in range(2,41):
        for j in range(2,41):
            N,B=code(i)
            M,C=code(j)
            numerator=add(add(N,M),{i+j:-2})
            denominator=add(add(B,C),{0:-1,i+j:1})
            s,e,F=scan((numerator,denominator))
            assert (s,e)==(min(i,j),1+(i==j))
            if e==2:
                assert F[0]=={i:2,2*i:-2}
    print("Scans: n=1..72 full scans and increments, n=13..72 all divisible splits.")
    print("Split categories and recovery:",dict(counts))
    print("Exceptional split n=16,b=4:",leading_terms(16,4,5),"next transformed marker=3")
    print("Final comparisons: 1521 ordered pairs of indices 2..40.")

def charts():
    # The four physical steps are assembled independently as
    # chart_out * local transformation * inverse(chart_in), then normalized.
    n=0
    for D in (Q(1,1024),Q(1,2**17)):
        P=D**4
        for a in (0,P,-P,P*(1-P)):
            for b in (0,-P,P,-2*P):
                for e in range(-3,4):
                    H1=1+37*D
                    H3=1+173*D*D
                    Hs=(H1,1/(H1*H3),H3,Q(1))
                    s,w=Q(10),Q(1)
                    X=diag(1,1)
                    for i,(aa,bb,d,H) in enumerate(zip((a,-D,-2*D,-b/D),(D,2*D,b/D,b),
                                                        (e,0,0,0),Hs)):
                        v=w*H*H
                        low=D*aa+bb*(1-aa*d)
                        out=Q(20) if i==3 else s+w*((H-1)*(D-H)+d*(H*H*aa+bb))/low
                        step=matrix([[1-aa*d,-d],[low,D-bb*d]])
                        src=matrix([[w,s],[0,1]])
                        dst=matrix([[v,out],[0,1]])
                        Y=mul(dst,mul(step,inverse(src)))
                        Y=tuple(tuple(x/H for x in r) for r in Y)
                        assert Y[0][0]+Y[1][1]==1+D
                        assert Y[0][0]*Y[1][1]-Y[1][0]*Y[0][1]==D
                        X=mul(Y,X)
                        w,s=v,out
                    assert (s,w)==(20,1)
                    edge=matrix([[1-a*e,-e],[P*a+b*(1-a*e),P-b*e]])
                    assert X==mul(matrix([[1,20],[0,1]]),mul(edge,matrix([[1,-10],[0,1]])))
                    n+=1
    print("Rational changes of chart: %d edges, %d individual spectra."%(n,4*n))

if __name__=="__main__":
    transfers()
    replay()
    charts()

