"""Independent exact product-likelihood, latent-class and stability checks.
No external data; these tests check finite models, not people or priority.
"""
from fractions import Fraction as F
from itertools import product
import random,json
R=random.Random(104)
checks={"product_testing":0,"latent_class":0,"perturbation":0}
def check(tag,p):
    assert p,tag
    checks[tag]+=1
def probvec(n):
    w=[R.randint(1,12) for _ in range(n)];return [F(x,sum(w)) for x in w]
def risk(P,Q,n):
    # use dynamic recursion of actual likelihood ratios, not the closed form
    from functools import lru_cache
    @lru_cache(None)
    def ov(k,u,v):
        if k==0:return min(u,v)
        return sum(ov(k-1,u*a,v*b) for a,b in zip(P,Q))
    return ov(n,F(1),F(1))/2

def label(mu,b,Q):
    return [sum(mu[x]*Q[x][y] for x in range(len(mu)) if b[x]==v) for y in range(len(Q[0])) for v in (0,1)]
def mm(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def posterior_return(P,Q):
    return sum((p*p+q*q)/(2*(p+q)) for p,q in zip(P,Q) if p+q)
# For a nested pair, all single-trial risks agree but the product risks need not.
mu=[F(1,4)]*4;b=[0,0,0,1];d=[0,1,1,1]
identity=[[F(i==j) for j in range(4)] for i in range(4)]
constant=[[F(1)] for _ in mu]
P=label(mu,b,identity);Q=label(mu,d,identity)
C=label(mu,b,constant);D=label(mu,d,constant)
witness={str(n):[str(risk(P,Q,n)),str(risk(C,D,n))] for n in range(1,7)}
check('product_testing',witness['1']==['1/4','1/4']);check('product_testing',witness['2']==['1/8','1/4'])
for _ in range(100):
    m=R.randint(2,5);mu=probvec(m);b=[R.randrange(2) for _ in mu];d=[R.randrange(2) for _ in mu]
    identity=[[F(i==j) for j in range(m)] for i in range(m)]
    const=[[F(1)] for _ in mu];garble=[probvec(R.randint(2,2)) for _ in mu]
    a=sum(u for u,x,y in zip(mu,b,d) if x==y)
    bfreq=sum(u*x for u,x in zip(mu,b));dfreq=sum(u*x for u,x in zip(mu,d))
    for n in range(1,5):
        lo=risk(label(mu,b,identity),label(mu,d,identity),n)
        hi=risk(label(mu,b,const),label(mu,d,const),n)
        mid=risk(label(mu,b,garble),label(mu,d,garble),n)
        check('product_testing',lo==a**n/2)
        check('product_testing',lo<=mid<=hi)
        if n==1 and (all(x<=y for x,y in zip(b,d)) or all(x>=y for x,y in zip(b,d))):
            check('product_testing',lo==mid==hi==(1-abs(bfreq-dfreq))/2)
    # independently derive full channel -> selective reveal -> constant chain.
    prev=hi=None
    for k in range(5):
        t=F(k,4);E=[[1-t]+[t*F(i==j) for j in range(m)] for i in range(m)]
        e=risk(label(mu,b,E),label(mu,d,E),3)
        if prev is not None: check('product_testing',e<=prev)
        prev=e
# Hidden class H∈{-1,+1}, class-specific form correlation H*r.
# Directly derive the likelihood of each observed mask and its outcomes.
for _ in range(100):
    p=F(R.randint(1,9),10);q=F(R.randint(1,9),10)
    low=max(F(0),p+q-1);high=min(p,q);r=F(R.randint(1,9),10)
    for c in [low,(low+high)/2,high]:
        masks=[((),1-p-q+c),((0,),p-c),((1,),q-c),((0,1),c)]
        outcomes=[(mask,val) for mask,w in masks for val in product((-1,1),repeat=len(mask))]
        lik=[]
        for h in (1,-1):
            row=[]
            for mask,val in outcomes:
                w=dict(masks)[mask]
                row.append(w*sum((1+h*r*x*y)/4 for x,y in product((-1,1),repeat=2) if tuple((x,y)[j] for j in mask)==val))
            lik.append(row)
        check('latent_class',all(sum(row)==1 for row in lik))
        P,Q=lik
        M=sum(max(a,b) for a,b in zip(P,Q))/2
        C=posterior_return(P,Q)
        check('latent_class',M==(1+c*r)/2)
        check('latent_class',C==(1+c*r*r)/2)
        # reconstruct from the compressed observation (erasure, plus, minus)
        cat=[0 if len(m)<2 else (1 if v[0]==v[1] else 2) for m,v in outcomes]
        collapsed=[[sum(row[i] for i,k in enumerate(cat) if k==z) for z in range(3)] for row in lik]
        target=[[1-c,c*(1+r)/2,c*(1-r)/2],[1-c,c*(1-r)/2,c*(1+r)/2]]
        check('latent_class',collapsed==target)
        check('latent_class',p+(q-c)*r*r>=p)
        # Fair class posterior-sampling transition eigenvalue, all horizons 1..5.
        K=[[C,1-C],[1-C,C]];power=[[F(i==j) for j in range(2)] for i in range(2)]
        for t in range(1,6):
            power=mm(power,K);check('latent_class',power[0][0]==power[1][1]==(1+(c*r*r)**t)/2)
    check('latent_class',p+(q-low)*r*r>=p+(q-high)*r*r and (1+low*r*r)/2<=(1+high*r*r)/2)
for _ in range(500):
    n=R.randint(2,9);P=probvec(n);Q=probvec(n);B=F(R.randint(1,20),7);f=[B*F(R.randint(0,20),20) for _ in P]
    tv=sum(abs(a-b) for a,b in zip(P,Q))/2
    check('perturbation',abs(sum((a-b)*x for a,b,x in zip(P,Q,f)))<=B*tv)
    witness_f=[B if a>b else F(0) for a,b in zip(P,Q)]
    check('perturbation',sum((a-b)*x for a,b,x in zip(P,Q,witness_f))==B*tv)
print(json.dumps({'checks':checks,'total':sum(checks.values()),'nested_truth_risk_full_vs_constant':witness,'interpretation':'exact synthetic checks only'},indent=2,sort_keys=True))
