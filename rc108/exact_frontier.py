from fractions import Fraction as F
import random,json
# The rational construction is imported without the optional numerical LP dependency.
from frontier import frontier,value

def main():
 rng=random.Random(3108); ncheck=0;examples=0
 for _ in range(500):
  n=rng.randrange(3,12);m=rng.randrange(1,n)
  raw=[rng.randrange(1,10) for i in range(n)];p=[F(x,sum(raw)) for x in raw]
  s=[F(i,n-1) for i in range(n)];t=[F(2*i+1,2*(n-1)) for i in rng.sample(range(n-1),m)]
  raw=[rng.randrange(1,10) for j in range(m)];w=[F(x,sum(raw)) for x in raw];h=[rng.choice([-1,0,1]) for i in range(n)]
  v0,items,floor=frontier(p,s,t,w,h); C=sum(c*cap for c,cap,*_ in items)
  for k in range(11):
   B=C*F(k,10);used=F(0);total=F(0);selected={};lam=F(0)
   for c,cap,price,i,direction in items:
    x=min(cap,(B-used)/c);selected[price,i]=x;used+=c*x;total+=x
    if x<cap and lam==0:lam=1/c
   # primal: directly reconstruct action probabilities, recompute true regret and TV
   R=F(0);V=F(0);T=sum(pi*hh for pi,hh in zip(p,h))
   for price,wt in zip(t,w):
    D=F(0)
    for i,(pi,score,hh) in enumerate(zip(p,s,h)):
     a=int(score>price);q=a+(1-2*a)*selected.get((price,i),0)/(wt*pi)
     assert 0<=q<=1;R+=wt*pi*abs(score-price)*abs(q-a);D+=pi*hh*q
    V+=wt*(abs(D)+abs(T-D))
   dual=lam*B+sum(cap*max(0,1-lam*c) for c,cap,*_ in items)
   assert R==used<=B and dual==total and V==v0-2*total and V==value(v0,items,B)[0] and V>=floor
   ncheck+=1
  examples+=1
 print(json.dumps({'fixtures':examples,'exact_primal_dual_certificates':ncheck},indent=2))
if __name__=='__main__':main()
