"""Independent exact posterior-kernel and syndrome-character verification (GF(2), GF(3))."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
import json

def add(a,b,p):return tuple((x+y)%p for x,y in zip(a,b))
def sub(a,b,p):return tuple((x-y)%p for x,y in zip(a,b))
def dot(a,b,p):return sum(x*y for x,y in zip(a,b))%p
def fixtures(p,n,m):
    X=list(product(range(p),repeat=n));Y=list(product(range(p),repeat=m))
    for flat in product(range(p),repeat=n*m):
        A=tuple(flat[i*n:(i+1)*n] for i in range(m));ax={x:tuple(dot(row,x,p) for row in A) for x in X}
        yield X,Y,A,ax

def test(p,X,Y,A,ax,w):
    zero=X[0];V=set(ax.values());fiber=len(X)//len(V)
    coset={y:min(add(y,v,p) for v in V) for y in Y};classes=defaultdict(list)
    for y in Y:classes[coset[y]].append(y)
    # Full posterior law computed from original likelihood; no syndrome reduction.
    denominators={y:sum(w[sub(y,ax[x],p)] for x in X) for y in Y}
    K={x:sum(w[y]*w[sub(y,ax[x],p)]/denominators[y] for y in Y if denominators[y]) for x in X}
    assert sum(K.values())==1
    # Construct exact increment law independently by syndrome pairs and uniform fibers.
    z=defaultdict(F)
    for C,es in classes.items():
        mass=sum(w[e] for e in es)
        if not mass:continue
        for e in es:
            for e1 in es:
                z[sub(e,e1,p)]+=w[e]*w[e1]/mass
    assert all(K[x]==z[ax[x]]/fiber for x in X)
    # Character eigenvalue computed from phase distribution; only rational arithmetic.
    # For p=3 the imaginary part vanishes by inversion symmetry.
    coeffs=0
    for ell in X:
        phases=[sum(K[x] for x in X if dot(ell,x,p)==j) for j in range(p)]
        if p==2:actual=phases[0]-phases[1]
        else:
            assert phases[1]==phases[2];actual=phases[0]-phases[1]
        a=next((v for v in Y if tuple(sum(v[j]*A[j][i] for j in range(len(A)))%p for i in range(len(ell)))==ell),None)
        if a is None:expected=F(0)
        else:
            expected=F(0)
            for C,es in classes.items():
                masses=[sum(w[e] for e in es if dot(a,e,p)==j) for j in range(p)];mass=sum(masses)
                if not mass:continue
                if p==2:expected+=(masses[0]-masses[1])**2/mass
                else:expected+=(sum(x*x for x in masses)-sum(masses[i]*masses[j] for i in range(p) for j in range(i+1,p)))/mass
        assert actual==expected and 0<=actual<=1,(A,ell,actual,expected)
        coeffs+=1
    return coeffs

def main():
    matrices=coeff=0;fixtures_count=0
    for p,maxdim in [(2,3),(3,2)]:
        for n in range(1,maxdim+1):
            for m in range(1,maxdim+1):
                for X,Y,A,ax in fixtures(p,n,m):
                    matrices+=1
                    # Correlated weights, some zero-probability syndromes, and deterministic noiseless case.
                    for raw in [[1+((i*i+3*i+len(X))%7) for i in range(len(Y))],[int(i==0) for i in range(len(Y))]]:
                        w={y:F(z,sum(raw)) for y,z in zip(Y,raw)}
                        coeff+=test(p,X,Y,A,ax,w);fixtures_count+=1
    # Explicit repetition of one row twice: shared errors vs independent flips.
    X=list(product(range(2),repeat=1));Y=list(product(range(2),repeat=2));A=((1,),(1,));ax={x:(x[0],x[0]) for x in X}
    examples={}
    for name,raw in [('shared',[3,0,0,1]),('independent',[9,3,3,1]),('opposed',[2,1,1,0])]:
        w={y:F(z,sum(raw)) for y,z in zip(Y,raw)};test(2,X,Y,A,ax,w)
        d={y:sum(w[sub(y,ax[x],2)] for x in X) for y in Y}
        k=sum(w[y]*w[sub(y,ax[(1,)],2)]/d[y] for y in Y if d[y]);examples[name]=str(1-2*k)
    print(json.dumps({'matrices':matrices,'noise_fixtures':fixtures_count,'exact_eigenvalue_checks':coeff,'repeated_row_examples':examples},indent=2))
if __name__=='__main__':main()
