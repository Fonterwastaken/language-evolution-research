"""Independent exact frontier construction, cross-checked against generic LP."""
from fractions import Fraction as F
import random,json

def frontier(p, scores, prices, weights, h):
    T=sum(x*y for x,y in zip(p,h)); lo=min(0,T); hi=max(0,T)
    base=F(0); items=[]
    for t,w in zip(prices,weights):
        a=[int(s>t) for s in scores]; d=sum(pi*hh*aa for pi,hh,aa in zip(p,h,a));
        base+=w*(abs(d)+abs(T-d))
        direction=1 if d<lo else -1 if d>hi else 0
        need=lo-d if d<lo else d-hi if d>hi else 0
        # Any move in the required direction has benefit |h_i|p_i per unit flip.
        for c,i,cap in sorted((abs(s-t),i,pi) for i,(s,pi,hh,aa) in enumerate(zip(scores,p,h,a)) if hh*(1-2*aa)==direction and direction):
            v=min(need,cap); need-=v
            if v: items.append((c,w*v, t,i,direction))
        assert need==0
    return base,sorted(items),abs(T)

def value(base,items,B):
    R=F(0); used=F(0)
    for c,cap,*_ in items:
        v=min(cap,(B-used)/c) if c else cap
        R+=v;used+=c*v
    return base-2*R,used

def lp(p,scores,prices,weights,h,B):
    import numpy as np
    from scipy.optimize import linprog
    n=len(p);m=len(prices);N=n*m+2*m; T=sum(x*y for x,y in zip(p,h))
    c=np.array([0.]*(n*m)+[float(w) for w in weights for _ in range(2)])
    ar=[];br=[]; cost=np.zeros(N);const=F(0)
    for j,(t,w) in enumerate(zip(prices,weights)):
        for i,(pi,s) in enumerate(zip(p,scores)):
            if s>t: const+=w*pi*(s-t)
            cost[j*n+i]=float(w*pi*(t-s))
        v=np.zeros(N);v[j*n:(j+1)*n]=[float(pi*hh) for pi,hh in zip(p,h)]
        for sign in [1,-1]:
            q=sign*v.copy();q[n*m+2*j]=-1;ar.append(q);br.append(0.)
            q=-sign*v.copy();q[n*m+2*j+1]=-1;ar.append(q);br.append(float(-sign*T))
    ar.append(cost);br.append(float(B-const))
    r=linprog(c,A_ub=np.array(ar),b_ub=np.array(br),bounds=[(0,1)]*(n*m)+[(0,None)]*(2*m),method='highs')
    assert r.success,r.message
    return r.fun

def main():
    rng=random.Random(108);tests=0;fixtures=0;maxerr=0
    for _ in range(150):
        n=rng.randrange(3,10);m=rng.randrange(2,7)
        z=[rng.randrange(1,12) for _ in range(n)];p=[F(x,sum(z)) for x in z]
        scores=[F(i,n-1) for i in range(n)];prices=[F(rng.randrange(0,n-1)*2+1,2*(n-1)) for _ in range(m)]
        z=[rng.randrange(1,12) for _ in range(m)];weights=[F(x,sum(z)) for x in z]
        h=[rng.choice([-1,0,1]) for _ in range(n)]
        base,items,floor=frontier(p,scores,prices,weights,h)
        C=sum(c*cap for c,cap,*_ in items)
        assert value(base,items,C)[0]==floor
        for i in range(6):
            B=C*F(i,5);v,u=value(base,items,B);assert u<=B and floor<=v<=base
            f=lp(p,scores,prices,weights,h,B);err=abs(float(v)-f);assert err<1e-8,(v,f)
            maxerr=max(maxerr,err);tests+=1
        fixtures+=1
    p=[F(1,4)]*4;scores=[F(i,3) for i in range(4)];prices=[F(1,6),F(1,2),F(5,6)];weights=[F(1,3)]*3;h=[0,0,1,-1]
    base,items,floor=frontier(p,scores,prices,weights,h);C=sum(c*cap for c,cap,*_ in items)
    print(json.dumps({'fixtures':fixtures,'lp_checks':tests,'max_lp_error':round(maxerr,12),'four_scene_example':{'zero_regret_tv':str(base),'minimum_regret_for_zero_tv':str(C),'floor':str(floor),'frontier':[{ 'budget':str(C*F(i,4)), 'tv':str(value(base,items,C*F(i,4))[0])} for i in range(5)]}},indent=2))
if __name__=='__main__':main()
