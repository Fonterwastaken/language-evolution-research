"""Independent exact channel reconstruction and randomized rational regression.
All simulated channels are mathematical fixtures, not empirical observations.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from pathlib import Path
import sys, random, json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'rc101'))
import verify as old
P={
 'A':(((0,),(1,),(2,3)),((0,1),(2,3)),((0,),(1,2),(3,))),
 'B':(((0,),(1,2),(3,)),((0,1),(2,3)),((0,1),(2,),(3,))),
 'H':(((0,),(1,2,3)),((0,1,2),(3,)),((0,1,2),(3,)))}
labels=(6,10)

def channel(prior,Q):
    n=len(prior); m=len(Q[0]); assert sum(prior)==1 and all(p>0 for p in prior)
    assert all(sum(r)==1 and all(x>=0 for x in r) for r in Q)
    w=[sum(prior[i]*Q[i][y] for i in range(n)) for y in range(m)]
    post=[[prior[i]*Q[i][y]/w[y] for i in range(n)] if w[y] else [F(0)]*n for y in range(m)]
    K=[[sum(Q[i][y]*post[y][j] for y in range(m)) for j in range(n)] for i in range(n)]
    M=sum(w[y]*max(post[y]) for y in range(m)); C=sum(prior[i]*K[i][i] for i in range(n))
    assert C==sum(w[y]*sum(p*p for p in post[y]) for y in range(m))
    assert all(sum(row)==1 and all(x>=0 for x in row) for row in K)
    assert all(prior[i]*K[i][j]==prior[j]*K[j][i] for i,j in product(range(n),repeat=2))
    return M,C,K,w,post

def scene_Q(parts):
    return [[F(int(x in cell),3) for part in parts for cell in part] for x in range(4)]

def lift(mu,Q,labels):
    return [[sum(mu[x]*Q[x][y] for x in range(len(mu)) if (b>>x)&1==l) for y in range(len(Q[0])) for l in (0,1)] for b in labels]

def known(parts,b):
    c=Counter()
    for part in parts:
        for cell in part: c[F(sum((b>>x)&1 for x in cell),len(cell))]+=F(len(cell),12)
    return dict(c)

def multiply(Q,G):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*G)] for row in Q]

def run():
    values={}; checks=0
    for name,part in P.items():
        inv=(8,14) if name=='H' else (6,12); fee=F(1,12) if name=='H' else F(1,48)
        v,win,_=old.solve(fee); assert inv in win
        for t,p in zip(old.T,part):
            assert any(q==p for _,_,q in old.opt(inv,t,fee)[1]); checks+=1
        Q=scene_Q(part); scene=channel([F(1,4)]*4,Q); A=lift([F(1,4)]*4,Q,labels); sem=channel([F(1,2)]*2,A)
        M,C,K,_,_=sem; assert K==[[C,1-C],[1-C,C]]
        counts=[tuple(int(r*12) for r in col) for col in zip(*A)]
        values[name]={'scene':str(scene[0]),'meaning_map':str(M),'meaning_return':str(C),'lambda':str(2*C-1),'counts':counts}
    assert [(values[x]['meaning_map'],values[x]['meaning_return']) for x in P]==[('7/12','41/72'),('2/3','47/72'),('2/3','11/18')]
    for b,r in zip(labels,(F(1,2),F(1,3))):
        assert known(P['A'],b)==known(P['B'],b)=={F(0):r/2,F(1,2):1-r,F(1):r/2}
    # Random full-support finite channels, including unequal priors and stochastic garblings.
    rng=random.Random(102)
    def law(n):
        w=[rng.randint(1,9) for _ in range(n)];return [F(a,sum(w)) for a in w]
    for _ in range(250):
        n,m,k=rng.randint(2,7),rng.randint(2,7),rng.randint(2,5)
        pi=law(n); Q=[law(m) for i in range(n)]; G=[law(k) for j in range(m)]; R=multiply(Q,G)
        M,C,K,w,post=channel(pi,Q); Mr,Cr,Kr,v,pr=channel(pi,R)
        assert M>=Mr and C>=Cr; checks+=2
        for z,i in product(range(k),range(n)):
            assert v[z]*pr[z][i]==sum(w[y]*G[y][z]*post[y][i] for y in range(m)); checks+=1
        f=[F(rng.randint(-9,9),3) for _ in range(n)]
        a=[sum(x*y for x,y in zip(p,f)) for p in post]; b=[sum(x*y for x,y in zip(p,f)) for p in pr]
        lhs=sum(pi[i]*(K[i][j]-Kr[i][j])*f[i]*f[j] for i,j in product(range(n),repeat=2))
        rhs=sum(w[y]*G[y][z]*(a[y]-b[z])**2 for y,z in product(range(m),range(k)))
        assert lhs==rhs>=0; checks+=1
        assert C-Cr==sum(w[y]*G[y][z]*sum((post[y][i]-pr[z][i])**2 for i in range(n)) for y,z in product(range(m),range(k)));checks+=1
        labs=[rng.randrange(1<<n) for _ in range(3)]
        A=lift(pi,Q,labs); Ag=lift(pi,R,labs)
        Gkeep=[[G[y][z] if l==b else F(0) for z in range(k) for b in (0,1)] for y in range(m) for l in (0,1)]
        assert multiply(A,Gkeep)==Ag;checks+=1
        # Doeblin minorization of a composed teacher/learner, signed-zero-mass contraction.
        T=[law(n) for _ in range(m)]; J=multiply(Q,T); eps=min(row[0] for row in Q)
        assert all(J[i][j]>=eps*T[0][j] for i,j in product(range(n),repeat=2))
        d=[x-y for x,y in zip(law(n),law(n))]; nxt=[sum(d[i]*J[i][j] for i in range(n)) for j in range(n)]
        assert sum(map(abs,nxt))<=(1-eps)*sum(map(abs,d));checks+=2
    return {'witnesses':values,'random_channel_fixtures':250,'exact_assertions_counted':checks}
if __name__=='__main__':print(json.dumps(run(),indent=2))
