"""Independent numerical LP cross-check of exact rational endpoint formula.
No external data. Seed fixed; numerical LP check is not a formal proof.
"""
from fractions import Fraction as F
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
import json

def endpoints(p,b,S):
    n=len(p);s=len(S);S=set(S)
    if s==0:return F(1),F(1)
    if s>b:return F(0),F(0)
    out=sorted(p[i] for i in range(n) if i not in S);r=len(out);k=b-s
    lo=max(F(0),sum(p[i] for i in S)-s+1)
    hi=min(p[i] for i in S)
    for j in range(k+1,r+1):
        hi=min(hi,(j-sum(out[r-j:]))/(j-k))
    for j in range(r-k+1,r+1):
        hi=min(hi,sum(out[:j])/(k-r+j))
    return lo,hi

def verify():
    rng=np.random.default_rng(20261216)
    ncases=0;maxerr=0.;frac_endpoints=0
    for n in range(2,8):
        for b in range(1,n):
            masks=list(combinations(range(n),b))
            A=np.array([[int(i in m) for m in masks] for i in range(n)])
            for k in range(12):
                w=rng.integers(0,8,len(masks));w[k%len(w)]+=1
                if k%3==0: w*=0;w[k%len(w)]=1
                p=[F(int(x),int(sum(w))) for x in A@w]
                rhs=np.array(p,dtype=float)
                for s in range(1,min(b+1,n-1)+1):
                    S=tuple(sorted(rng.choice(n,s,replace=False).tolist()))
                    c=np.array([int(set(S).issubset(m)) for m in masks]);lo,hi=endpoints(p,b,S)
                    x=linprog(c,A_eq=A,b_eq=rhs,bounds=(0,None),method='highs')
                    y=linprog(-c,A_eq=A,b_eq=rhs,bounds=(0,None),method='highs')
                    assert x.success and y.success,(n,b,p,S)
                    err=max(abs(x.fun-float(lo)),abs(-y.fun-float(hi)))
                    assert err<1e-8,(n,b,p,S,lo,hi,x.fun,y.fun)
                    maxerr=max(maxerr,err);ncases+=1;frac_endpoints+=int(hi.denominator>1)
    return {'fixtures':ncases,'lp_optimizations':2*ncases,'noninteger_upper_endpoints':frac_endpoints,'max_abs_error':maxerr,'status':'pass','seed':20261216,'interpretation':'exact rational formula vs independent floating-point linear programming; not formal verification'}
if __name__=='__main__':print(json.dumps(verify(),indent=2))
