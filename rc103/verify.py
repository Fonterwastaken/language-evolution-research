"""Independent exact enumeration of stochastic posterior resampling and semantic categories."""
from fractions import Fraction as F
from itertools import product
import random,json

def matmul(A,B):
 return [[sum((a*b for a,b in zip(row,col)),F(0)) for col in zip(*B)] for row in A]
def posterior_kernel(pi,Q):
 w=[sum((p*row[y] for p,row in zip(pi,Q)),F(0)) for y in range(len(Q[0]))]
 return [[sum((Q[i][y]*pi[j]*Q[j][y]/w[y] for y in range(len(w)) if w[y]),F(0)) for j in range(len(pi))] for i in range(len(pi))]
def cross(pi,K,f,g):
 return sum((pi[i]*f[i]*K[i][j]*g[j] for i,j in product(range(len(pi)),repeat=2)),F(0))
def action(K,f):return [sum((k*x for k,x in zip(row,f)),F(0)) for row in K]
def channel(states,p,q,c):
 # Observation contains mask and values. Four disjoint categories; no hidden schedule.
 obs=[(m,tuple(s[i] for i in m)) for m in [(),(0,),(1,),(0,1)] for s in states]
 obs=list(dict.fromkeys(obs));w={():1-p-q+c,(0,):p-c,(1,):q-c,(0,1):c}
 return [[w[m] if tuple(s[i] for i in m)==v else F(0) for m,v in obs] for s in states]

def check_categorical():
 rng=random.Random(103);checks=0
 for _ in range(120):
  nx,ny=rng.randrange(2,5),rng.randrange(2,5);states=list(product(range(nx),range(ny)))
  weights=[rng.randrange(1,21) for _ in states];pi=[F(v,sum(weights)) for v in weights]
  raw=[F(rng.randrange(-5,6)) for _ in range(nx)];avg=sum((v*raw[s[0]] for v,s in zip(pi,states)),F(0));f=[raw[s[0]]-avg for s in states]
  v=sum((a*b*b for a,b in zip(pi,f)),F(0));e=F(0)
  for y in range(ny):
   ids=[i for i,s in enumerate(states) if s[1]==y];w=sum((pi[i] for i in ids),F(0));e+=sum((pi[i]*f[i] for i in ids),F(0))**2/w
  assert 0<=e<=v;checks+=1
  p,q=F(rng.randrange(1,10),10),F(rng.randrange(1,10),10);lo=max(F(0),p+q-1);hi=min(p,q)
  for c in sorted({lo,hi,(lo+hi)/2}):
   Q=channel(states,p,q,c);K=posterior_kernel(pi,Q)
   assert all(sum(row)==1 and min(row)>=0 for row in Q+K);checks+=1
   assert all(pi[i]*K[i][j]==pi[j]*K[j][i] for i,j in product(range(len(pi)),repeat=2));checks+=1
   assert cross(pi,K,f,f)==p*v+(q-c)*e;checks+=1
  assert p*v+(q-lo)*e>=p*v+(q-hi)*e;checks+=1
 return checks

def check_binary():
 states=list(product([-1,1],repeat=2));checks=0
 for rho,p in product([F(-3,4),F(-1,2),F(0),F(1,2),F(3,4)],[F(1,5),F(1,2),F(4,5)]):
  pi=[(1+rho*x*y)/4 for x,y in states]
  for c in [max(F(0),2*p-1),p,(max(F(0),2*p-1)+p)/2]:
   K=posterior_kernel(pi,channel(states,p,p,c));lp=p+(p-c)*rho;lm=p-(p-c)*rho
   for f,eig in [([1]*4,F(1)),([x+y for x,y in states],lp),([x-y for x,y in states],lm),([x*y-rho for x,y in states],c)]:
    assert action(K,f)==[eig*x for x in f];checks+=1
   a=[x for x,y in states];f=a
   for t in range(1,9):
    f=action(K,f);cov=sum((w*x*z for w,x,z in zip(pi,a,f)),F(0))
    assert cov==(1+rho)/2*lp**t+(1-rho)/2*lm**t;checks+=1
 return checks

def check_entailment():
 rng=random.Random(104);checks=0
 for _ in range(200):
  n,m=rng.randrange(2,8),rng.randrange(2,8);wt=[rng.randrange(1,10) for _ in range(n)];mu=[F(v,sum(wt)) for v in wt];Q=[]
  for i in range(n):
   row=[rng.randrange(1,10) for _ in range(m)];Q.append([F(v,sum(row)) for v in row])
  b=[F(rng.randrange(0,2)) for _ in range(n)];d=[max(v,F(rng.randrange(0,2))) for v in b]
  A=[[sum((mu[x]*Q[x][y]*(lab[x] if z else 1-lab[x]) for x in range(n)),F(0)) for y in range(m) for z in [0,1]] for lab in [b,d]]
  assert all(sum(row)==1 for row in A);checks+=1
  assert sum(abs(a-b) for a,b in zip(*A))/2==sum(w*(v-u) for w,u,v in zip(mu,b,d));checks+=1
 return checks

def known_channel(parts,lab):
 # Each cell occurs under exactly one price; six trials per truth label.
 return [[F(sum((x in lab)==bool(b) for x in cell),6) for p in parts for cell in p] for b in [0,1]]
def check_blackwell():
 A=[[[0],[1],[2,3]],[[0,1],[2,3]],[[0],[1,2],[3]]];B=[[[0],[1,2],[3]],[[0,1],[2,3]],[[0,1],[2],[3]]];checks=0;out=[]
 for lab in [{1,2},{1,3}]:
  coarse=[]
  for parts in [A,B]:
   Q=known_channel(parts,lab);w=[(a+b)/2 for a,b in zip(*Q)];cat=[b/(a+b) for a,b in zip(*Q)];cats=[F(0),F(1,2),F(1)]
   G=[[F(int(v==c)) for c in cats] for v in cat];R=matmul(Q,G);wc=[sum(wy for wy,v in zip(w,cat) if v==c) for c in cats]
   S=[[wy/wc[i] if v==c else F(0) for wy,v in zip(w,cat)] for i,c in enumerate(cats)]
   assert all(sum(row)==1 and min(row)>=0 for row in G+S);checks+=1
   assert matmul(R,S)==Q;checks+=1;coarse.append(R)
  assert coarse[0]==coarse[1];checks+=1
  out.append([[str(v) for v in row] for row in coarse[0]])
 return checks,out
if __name__=='__main__':
 b,w=check_blackwell();a=check_categorical();c=check_binary();d=check_entailment()
 print(json.dumps({'categorical_checks':a,'binary_checks':c,'entailment_checks':d,'blackwell_checks':b,'total':a+b+c+d,'common_erasure_channels':w},indent=2))
