from fractions import Fraction as F
from itertools import product
import random

def partitions(n):
    if n==0:
        yield ()
        return
    for p in partitions(n-1):
        yield p+((n-1,),)
        for j in range(len(p)):
            yield p[:j]+(p[j]+(n-1,),)+p[j+1:]

def arch():
    rng=random.Random(115)
    checks=optimal=0
    for n in range(2,7):
        ps=list(partitions(n))
        for _ in range(12):
            p=[rng.randrange(1,8) for i in range(n)]
            t=[F(2*i+1,2) for i in range(n-1)]
            w=[rng.randrange(1,8) for i in t]
            def cell(c):
                return sum(wj*min(sum(p[i]*max(0,i-tj) for i in c),sum(p[i]*max(0,tj-i) for i in c)) for tj,wj in zip(t,w))
            scores=[(sum(cell(c) for c in part),part) for part in ps]
            for k in range(1,n+1):
                best=min(v for v,part in scores if len(part)<=k)
                for v,part in scores:
                    if len(part)>k: continue
                    checks+=1
                    if v==best:
                        optimal+=1
                        assert len(part)==k and all(max(c)-min(c)+1==len(c) for c in part)
    return checks,optimal

def norm2(c):
    q=len(c)
    if q==2: return (c[0]-c[1])**2
    if q==3: return sum(x*x for x in c)-sum(c[i]*c[j] for i in range(3) for j in range(i))
    return (c[0]-c[2])**2+(c[1]-c[3])**2

def realchar(c):
    q=len(c)
    if q==2: return c[0]-c[1]
    if q==3:
        assert c[1]==c[2]
        return c[0]-(c[1]+c[2])/2
    assert c[1]==c[3]
    return c[0]-c[2]

def spectra():
    matrices=fixtures=eigen=0
    for q in (2,3,4):
        shapes=[(1,1),(1,2),(2,1)]+([(2,2)] if q<4 else [])
        for n,m in shapes:
            X=list(product(range(q),repeat=n)); Y=list(product(range(q),repeat=m))
            dot=lambda x,y:sum(a*b for a,b in zip(x,y))%q
            sub=lambda x,y:tuple((a-b)%q for a,b in zip(x,y))
            add=lambda x,y:tuple((a+b)%q for a,b in zip(x,y))
            for coeff in product(range(q),repeat=n*m):
                A={x:tuple(dot(coeff[j*n:(j+1)*n],x) for j in range(m)) for x in X}
                V=set(A.values()); unseen=set(Y); cosets=[]
                while unseen:
                    y=min(unseen); C={add(y,v) for v in V}; cosets.append(C); unseen-=C
                matrices+=1
                for kind in (0,1):
                    raw=[1+(j*7+sum(coeff))%9 if kind==0 else (j*5+sum(coeff))%4 for j in range(len(Y))]
                    if not sum(raw): raw[0]=1
                    w={y:F(z,sum(raw)) for y,z in zip(Y,raw)}
                    L={(x,y):w[sub(y,A[x])] for x in X for y in Y}
                    D={y:sum(L[x,y] for x in X) for y in Y}
                    K={(x,z):sum(L[x,y]*L[z,y]/D[y] for y in Y if D[y]) for x in X for z in X}
                    assert all(sum(K[x,z] for z in X)==1 for x in X)
                    assert all(K[x,z]==K[X[0],sub(z,x)] for x in X for z in X)
                    fixtures+=1
                    for ell in X:
                        c=[sum(K[X[0],z] for z in X if dot(ell,z)==i) for i in range(q)]
                        actual=realchar(c)
                        vs=[v for v in Y if all(dot(v,A[x])==dot(ell,x) for x in X)]
                        if not vs: predicted=0
                        else:
                            v=vs[0]; predicted=0
                            for C in cosets:
                                mass=sum(w[y] for y in C)
                                if mass:
                                    c=[sum(w[y] for y in C if dot(v,y)==i)/mass for i in range(q)]
                                    predicted+=mass*norm2(c)
                        assert actual==predicted and 0<=actual<=1
                        eigen+=1
    return matrices,fixtures,eigen

def bridge():
    checks=0
    for P in product(range(5),repeat=3):
        if sum(P)==0: continue
        for Q in product(range(5),repeat=3):
            if sum(Q)==0: continue
            p=[F(x,sum(P)) for x in P];q=[F(x,sum(Q)) for x in Q]
            tv=sum(abs(a-b) for a,b in zip(p,q))/2
            lam=sum((a-b)**2/(2*(a+b)) for a,b in zip(p,q) if a+b)
            assert tv**2<=lam<=tv
            checks+=1
    return checks

if __name__=='__main__':
    print(dict(architecture=arch(),spectra=spectra(),binary_bridge=bridge()))
