from fractions import Fraction as F
from itertools import product

def lam(w):
    return sum(((w[i]-w[len(w)-1-i])**2/(w[i]+w[len(w)-1-i])
                for i in range(len(w)//2) if w[i]+w[len(w)-1-i]),F(0))

def marginal(w,r,i):
    return sum((w[j] for j in range(2**r) if j & (1<<(r-1-i))),F(0))

def main():
    grid=[F(i,20) for i in range(11)]
    pairs=triples=roots=0
    for a,b in product(grid,repeat=2):
        if a>b: continue
        lo=(1-2*a)**2
        hi=1-4*a*b/(a+b) if a+b else F(1)
        for t in range(21):
            c=a*F(t,20)
            w=[1-a-b+c,b-c,a-c,c]
            assert lo<=lam(w)<=hi
            pairs+=1
        assert lam([1-a-b,b,a,F(0)])==hi
        if a<F(1,2):
            q=(b-a)/(1-2*a)
            w=[(1-a)*(1-q),(1-a)*q,a*q,a*(1-q)]
            assert lam(w)==lo
        else: assert lam([F(1,2),F(0),F(0),F(1,2)])==lo
    for a,b,c in product(grid,repeat=3):
        s=a+b+c
        w=[F(0)]*8
        if s<=1: w[0],w[4],w[2],w[1]=1-s,a,b,c
        else: w[0],w[6],w[5],w[3]=1-s/2,(a+b-c)/2,(a+c-b)/2,(b+c-a)/2
        assert min(w)>=0 and sum(w)==1
        assert [marginal(w,3,i) for i in range(3)]==[a,b,c]
        assert lam(w)==1
        triples+=1
    # Independently calculate observable-root TV from signed masses.
    for a,b in product([F(1,7),F(2,7),F(3,7)],repeat=2):
        for q1,q2 in product(product([0,1],repeat=2),repeat=2):
            for t in range(11):
                w=[F(t,10),1-F(t,10)]
                Q=[q1,q2]
                tv=sum(abs(w[i]*(a*(Q[i][0]==z)-b*(Q[i][1]==z))) for i in range(2) for z in range(2))
                assert tv==abs(a-b)+2*min(a,b)*sum(w[i] for i in range(2) if Q[i][0]!=Q[i][1])
                roots+=1
    print(dict(two_report_checks=pairs,three_report_constructions=triples,visible_root_checks=roots))
if __name__=='__main__': main()
