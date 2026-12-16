"""Exact joint-posterior feasibility and sharp two-label BSC envelope.
Every fixture constructs the common scene channel from a posterior split, then
independently recovers Bayes MAP and posterior-sampling transition from likelihoods.
"""
from fractions import Fraction as F
from itertools import product
import random,json

def bounds(t,u,r):
    z=min(t,u); s=t+u; g=abs(t-u)
    if not z:
        return (F(0),F(1)) if g<=1-abs(r) else None
    lo=max(F(0),(s-1-r)/(2*z));hi=min(F(1),(1-r-g)/(2*z))
    return (lo,hi) if lo<=hi else None

def split(w,a,b,j):
    assert sum(w)==1 and sum(v*x for v,x in zip(w,a))==sum(v*x for v,x in zip(w,b))==F(1,2)
    l=[max(F(0),x+y-1) for x,y in zip(a,b)];h=[min(x,y) for x,y in zip(a,b)]
    L=sum(v*x for v,x in zip(w,l));H=sum(v*x for v,x in zip(w,h))
    if not L<=j<=H:return None
    q=F(0) if L==H else (j-L)/(H-L)
    mass=[[v*z for z in (1-x-y+k,y-k,x-k,k)] for v,x,y,lo,hi in zip(w,a,b,l,h) for k in [lo+q*(hi-lo)]]
    prior=[j,F(1,2)-j,F(1,2)-j,j]
    assert all(v>=0 for row in mass for v in row)
    assert [sum(col) for col in zip(*mass)]==prior
    assert [sum(row) for row in mass]==w
    for row,v,x,y in zip(mass,w,a,b):assert row[2]+row[3]==v*x and row[1]+row[3]==v*y
    # Build channel on support, then independently reconstruct actual two label likelihoods.
    Q=[[row[i]/prior[i] for row in mass] if prior[i] else [F(1)]+[F(0)]*(len(w)-1) for i in range(4)]
    assert all(sum(row)==1 and min(row)>=0 for row in Q)
    like=[[sum(prior[i]*Q[i][z] for i in range(4) if (i>>(1-bidx))&1==v) for z,v in product(range(len(w)),(0,1))] for bidx in (0,1)]
    assert all(sum(row)==1 for row in like)
    M=sum(max(x,y)/2 for x,y in zip(*like));C=sum((x*x+y*y)/(2*(x+y)) for x,y in zip(*like) if x+y)
    K=[[sum(like[i][z]*like[k][z]/(like[0][z]+like[1][z]) for z in range(len(like[0])) if like[0][z]+like[1][z]) for k in (0,1)] for i in (0,1)]
    assert K==[[C,1-C],[1-C,C]]
    assert M==F(1,2)+sum(v*abs(x-y)/2 for v,x,y in zip(w,a,b))
    assert C==F(1,2)+sum(v*(x-y)**2/(2*(x+y)*(2-x-y)) for v,x,y in zip(w,a,b) if 0<x+y<2)
    return M,C

def run():
    feasible=infeasible=0;rows=[];grid=[F(i,8) for i in range(9)]
    for t,u,r in product(grid,grid,[2*z-1 for z in grid]):
        s=t+u;g=abs(t-u);B=bounds(t,u,r)
        ds=set(grid)
        if B:ds.update([*B,sum(B)/2])
        prev=None
        for d in sorted(ds):
            w=[(1-d)/2,d/2,d/2,(1-d)/2];a=[(1+t)/2]*2+[(1-t)/2]*2;b=[(1+u)/2,(1-u)/2]*2
            x=split(w,a,b,(1+r)/4)
            if not t or not u:
                # d is a redundant artificial category when one signal vanishes.
                expected=g<=1-abs(r)
            else:expected=B is not None and B[0]<=d<=B[1]
            assert (x is not None)==expected,(t,u,r,d,B,x)
            if x is None:infeasible+=1;continue
            feasible+=1
            same=F(0) if s==2 else g*g/(8-2*s*s)
            opp=s*s/(8-2*g*g)
            assert x==(F(1,2)+((1-d)*g+d*s)/4,F(1,2)+(1-d)*same+d*opp)
            if prev is not None:assert prev[0]<=x[0] and prev[1]<=x[1]
            prev=x
        if t==u==F(1,2) and r in (-1,F(-1,2),0,F(1,2),1):rows.append({'rho':r,'d_range':B})
    rng=random.Random(105);general=0
    for _ in range(400):
        # Construct arbitrary joint-posterior distribution by a random common stochastic channel.
        j=F(rng.randrange(17),32);prior=[j,F(1,2)-j,F(1,2)-j,j];m=rng.randrange(2,7)
        Q=[]
        for i in range(4):
            v=[rng.randrange(1,9) for _ in range(m)];Q.append([F(x,sum(v)) for x in v])
        w=[sum(prior[i]*Q[i][y] for i in range(4)) for y in range(m)]
        a=[sum(prior[i]*Q[i][y] for i in (2,3))/w[y] for y in range(m)]
        b=[sum(prior[i]*Q[i][y] for i in (1,3))/w[y] for y in range(m)]
        assert split(w,a,b,j) is not None;general+=1
    return {'feasible_BSC_fixtures':feasible,'infeasible_BSC_fixtures':infeasible,'arbitrary_channel_fixtures':general,'example_ranges':rows}
if __name__=='__main__':print(json.dumps(run(),default=str,indent=2))
