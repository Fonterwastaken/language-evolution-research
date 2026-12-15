"""RC99 independent-in-implementation rational checks; no external or Lean review."""
from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from random import Random
from math import prod
C=Counter(); rng=Random(99)
def ck(tag,x):
    if not x: raise AssertionError(tag)
    C[tag]+=1
# P1: same independent source X, same individual BSC, same pair geometry,
# different multiway Bayes success. Uniform cue alphabets padded to 16 labels.
X=list(product((-1,1), repeat=4))
for theta in (F(1,16),F(1,8),F(1,4)):
    successes=[]
    for parity in (None,1,-1):
        Z=[z for z in X if parity is None or prod(z)==parity]
        P={(x,z): F(1,16*len(Z))*(1+theta*sum(a*b for a,b in zip(x,z))) for x in X for z in Z}
        ck('P1 joint nonnegative',min(P.values())>=0)
        for x in X: ck('P1 common source marginal',sum(P[x,z] for z in Z)==F(1,16))
        for z in Z:
            mu=sum(P[x,z] for x in X)
            ck('P1 cue uniform',mu==F(1,len(Z)))
            for i in range(4):ck('P1 BSC posterior',sum(x[i]*P[x,z] for x in X)==mu*theta*z[i])
        for i,j in combinations(range(4),2):ck('P1 pair distance',sum(z[i]!=z[j] for z in Z)*2==len(Z))
        S=sum(max(sum(P[x,z] for x in X if x[i]==y) for i in range(4)) for z in Z for y in (-1,1))/4
        expected=(1+theta*(1-F(sum(len(set(z))==1 for z in Z),len(Z))))/4
        ck('P1 exact multiway success',S==expected);successes.append(S)
    ck('P1 distinct multiway with same pair geometry',successes[2]-successes[0]==successes[0]-successes[1]==theta/32)
# P2: construct transition kernel directly from conditional probabilities,
# not the previously factored drift identity. Include disjoint BSC orbits,
# uninformative and perfectly informative outcomes. Integer beta for exact arithmetic.
for _ in range(150):
    masses=[F(rng.randrange(1,10)) for _ in range(3)]; masses=[x/sum(masses) for x in masses]
    L=F(rng.randrange(2,12),rng.randrange(1,2)); e=1/(1+L)
    p=[masses[0]*(1-e),masses[0]*e,masses[1],masses[2],F(0)]
    q=[p[1],p[0],p[2],F(0),p[3]]
    R=F(rng.randrange(2,8));
    for b in (1,2,3,4):
        f=[(R*x)**b/((R*x)**b+y**b) for x,y in zip(p,q)]
        u=sum(x*y for x,y in zip(p,f));v=sum(x*y for x,y in zip(q,f)); t=R**b/(1+R**b);pi=v/(1-u+v)
        ck('P2 stationary balance',pi==pi*u+(1-pi)*v)
        ck('P2 symmetric powered sign',pi==t if b==1 else pi<t)
    # beta=1/2: choose squared likelihood odds and prior to keep roots rational.
    a=R; s=L; odds=s*s; e=1/(1+odds)
    p=[masses[0]*(1-e),masses[0]*e,masses[1],masses[2],F(0)];q=[p[1],p[0],p[2],F(0),p[3]]
    f=[a*s/(1+a*s),a/(a+s),a/(1+a),F(1),F(0)]
    u=sum(x*y for x,y in zip(p,f));v=sum(x*y for x,y in zip(q,f));pi=v/(1-u+v)
    ck('P2 flattened sign',pi>a/(1+a))
# P3: independent direct tree optimisation for all Boolean inventories,
# unequal scene masses, n=4,5, nonuniform prices; check strict class gap
# without using the previous two-matching formula.
for _ in range(12):
    n=rng.choice((4,5));m=rng.choice(range(2,n-1));e=sorted(F(x,20) for x in rng.sample(range(21),n));p=[F(rng.randrange(1,10)) for i in e];p=[x/sum(p) for x in p]
    prices=[(a+b)/2 for a,b in zip(e,e[1:])]; w=[F(rng.randrange(1,10)) for t in prices];w=[x/sum(w) for x in w]
    preds=[mask for mask in range(1,1<<n) if not mask&1]; cuts={((1<<n)-1)^((1<<i)-1) for i in range(1,n)}
    Is=list(combinations(preds,m)); B=(e[-1]-e[0])/4
    D=min(wi*min(p[i],p[i+1])*(e[i+1]-e[i])/2 for i,wi in enumerate(w));a0=min(p)*min(b-a for a,b in zip(e,e[1:]));delta=a0*D/(a0+B)
    def cost(I,g,one=False):
        total=F(0)
        for t,wi in zip(prices,w):
            @lru_cache(None)
            def solve(S,used):
                loss=min(sum(p[i]*max(F(0),e[i]-t) for i in S),sum(p[i]*max(F(0),t-e[i]) for i in S))
                if one and used:return loss
                for j,mask in enumerate(I):
                    if used&(1<<j):continue
                    u=tuple(i for i in S if mask&(1<<i));v=tuple(i for i in S if not mask&(1<<i))
                    if u and v:loss=min(loss, (g*sum(p[i] for i in S) if used else 0)+solve(u,used|1<<j)+solve(v,used|1<<j))
                return loss
            total+=wi*solve(tuple(range(n)),0)
        return total
    one={I:cost(I,0,True) for I in Is}; Rm=min(one.values()); high=B-delta/(m-1)+delta/(2*(m-1))
    low={I:cost(I,0) for I in Is}; hi={I:cost(I,high) for I in Is}
    ck('P3 strict free composition improvement',min(low.values())<Rm)
    ck('P3 high fee plateau below B',min(hi.values())==Rm)
    for I in Is:
        mono=all(x in cuts for x in I)
        if not mono: ck('P3 one-read uniform gap',one[I]>=Rm+delta)
        if low[I]==min(low.values()):ck('P3 low optimum nonmonotone',not mono)
        if hi[I]==Rm:ck('P3 high optimum cuts',mono)
for k,v in sorted(C.items()): print(k,v)
print('TOTAL',sum(C.values()))
