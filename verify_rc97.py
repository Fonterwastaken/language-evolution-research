from fractions import Fraction as F
from itertools import product, combinations
from math import comb
count=[0,0,0]
def ck(i,b):
    assert b
    count[i]+=1
# P1: enumerate actual cue-label outcomes versus collapsed mixture.
def err(k,A):
    return sum(F(comb(k,h),2)*min(A**h*(1-A)**(k-h),(1-A)**h*A**(k-h)) for h in range(k+1))
def mix(n,d,A):
    return sum(comb(n,k)*d**k*(1-d)**(n-k)*err(k,A) for k in range(n+1))
for A in [F(1,2),F(2,3),F(3,4),F(1)]:
  for n in range(1,6):
    prev=F(1,2)
    for d in [F(i,8) for i in range(9)]:
      p=[(1-d)*A,(1-d)*(1-A),d*A,d*(1-A)]; q=p[:2]+p[2:][::-1]
      direct=F(0)
      for seq in product(range(4),repeat=n):
        x=y=F(1)
        for j in seq:x*=p[j];y*=q[j]
        direct+=min(x,y)/2
      z=mix(n,d,A)
      ck(0,z==direct);ck(0,z>=F(1,2)*(1-d)**n);ck(0,z<=prev)
      if d and A>F(1,2):ck(0,z<prev)
      if A==1:ck(0,z==F(1,2)*(1-d)**n)
      prev=z
# P2: exact nonlinear masks, MAP maximizers and threshold.
for n in (1,2,3):
  H=list(product((0,1),repeat=n))
  masks=[s for k in range(1,n+1) for s in combinations(range(n),k)]
  for bits in range(1,2**len(H)-1):
    C=[h for j,h in enumerate(H) if bits>>j&1]; I=[h for h in H if h not in C]
    for S in masks:
      dist=lambda h,y:sum(h[i]!=b for i,b in zip(S,y))
      Y=list(product((0,1),repeat=len(S)));D=max(min(dist(h,y) for h in C) for y in Y)
      for r in (F(2),F(3)):
        for R in (F(3,2),r,r**2,r**3,r**3+1):
          ok=all(R*max(r**(-dist(h,y)) for h in C)>max(r**(-dist(h,y)) for h in I) for y in Y)
          ck(1,ok==(R>r**D))
for a,L,s in product([F(3,2),F(2),F(4),F(9)],[F(2),F(3),F(5),F(9)],[F(1),F(3,2),F(2),F(3),F(9),F(16)]):
  t=a/(a+1);e=1/(L+1);p=a*s/(a*s+1);q=a/(a+s);u=(1-e)*p+e*q;v=e*p+(1-e)*q
  D=v-t+t*(u-v);rhs=a*(a-1)*(s-1)*(L-s)/((L+1)*(a+1)*(a+s)*(a*s+1))
  ck(1,D==rhs);ck(1,(v/(1-u+v)-t)*(1-u+v)==D)
u=F(1,16)*F(4,53)+F(15,16)*F(100,109);v=F(7,16)*F(4,53)+F(9,16)*F(100,109)
ck(1,v/(1-u+v)==F(3172,3953)>F(4,5))
# P3: enumerate all inventories of two predicates and their optimal trees.
def opt(scores,t,gamma,inventory):
    def go(cell,remaining,used):
      if not cell:return F(0)
      loss=min(sum(max(F(0),scores[i]-t)/4 for i in cell),sum(max(F(0),t-scores[i])/4 for i in cell))
      for m in remaining:
        a=tuple(i for i in cell if m>>i&1);b=tuple(i for i in cell if not(m>>i&1))
        if a and b:
          rem=tuple(x for x in remaining if x!=m)
          loss=min(loss,(gamma*len(cell)/4 if used else 0)+go(a,rem,True)+go(b,rem,True))
      return loss
    return go(tuple(range(4)),inventory,False)
for gaps in product(range(1,5),repeat=3):
  total=sum(gaps);scores=[F(0),F(gaps[0],total),F(sum(gaps[:2]),total),F(1)]
  h=[F(x,total*8) for x in gaps];g=2*h[0]*h[2]/(h[0]+h[2]);k=1/sum(1/x for x in h);w=[k/x for x in h];prices=[(scores[i]+scores[i+1])/2 for i in range(3)]
  for gamma in (F(0),g/2,g,2*g):
    actual=min(sum(wi*opt(scores,t,gamma,inv) for wi,t in zip(w,prices)) for inv in combinations(range(1,8),2))
    expected=min(k,w[0]*min(h[0],gamma/2)+w[2]*min(h[2],gamma/2))
    ck(2,actual==expected)
  for weights in ([1,1,1],[1,2,3],[3,2,1],[1,5,1]):
    norm=sum(weights);v=[F(x,norm) for x in weights];D=min(x*y for x,y in zip(v,h))
    ck(2,v[0]*min(h[0],g/2)+v[2]*min(h[2],g/2)>=D)
print('RC97 exact checks P1/P2/P3:',count,'total:',sum(count))
