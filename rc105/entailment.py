"""Adversarial extension to all nonconstant truth functions and nested labels."""
from audit import *

def errors(counts,nmax):
    ds={(1,1):1};h=Counter(counts);out=[]
    for n in range(1,nmax+1):
        nd=defaultdict(int)
        for (x,y),w in ds.items():
            for (a,b),c in h.items():nd[x*a,y*b]+=w*c
        ds=nd
        out.append(F(sum(min(x,y)*w for (x,y),w in ds.items()),2*12**n))
    return out

def run():
    low=[]
    for inv in invs:
        for trip in product(policies(inv),repeat=3):
            p=tuple(r[0] for r in trip)
            if sum(r[1] for r in trip)==4 and sum(gross(part,t) for part,t in zip(p,(1,3,5)))==0:low.append((inv,p))
    groups=defaultdict(list)
    for i,p in low:
        for b,d in combinations(range(1,15),2):
            m,c,_=metrics(p,b,d);groups[(b,d,sig(p,b),sig(p,d))].append((m,c,i,p))
    maxM=maxC=F(0);eq=rev=pairs=0
    for k,vs in groups.items():
        for a,b in combinations(vs,2):
            pairs+=1;dm=a[0]-b[0];dc=a[1]-b[1]
            maxM=max(maxM,abs(dm));maxC=max(maxC,abs(dc))
            eq+=int(dm==0 and dc!=0);rev+=int(dm*dc<0)
    P=(((0,),(1,2),(3,)),((0,1),(2,3)),((0,1),(2,),(3,)))
    Q=(((0,),(1,),(2,3)),((0,1),(2,3)),((0,2),(1,),(3,)))
    assert ((6,12),P) in low and ((10,12),Q) in low
    for b in (1,3):assert sig(P,b)==sig(Q,b)
    m,c,k=metrics(P,1,3);v,d,l=metrics(Q,1,3)
    assert m==v==F(5,8) and c==F(7,12) and d==F(11,18)
    e,f=errors(k,10),errors(l,10)
    assert f==[F(1,2)*F(3,4)**n for n in range(1,11)]
    assert e[0]==f[0] and all(x>y for x,y in zip(e[1:],f[1:]))
    return {'nonconstant_label_pairs':91,'policy_label_rows':728,'groups':len(groups),'matched_policy_pairs':pairs,'max_map_gap':maxM,'max_return_gap':maxC,'same_MAP_different_return':eq,'rank_reversals':rev,'nested_example':{'labels':[1,3],'P':{'parts':P,'map':m,'return':c,'errors_n1_10':e,'counts':k},'Q':{'parts':Q,'map':v,'return':d,'errors_n1_10':f,'counts':l}}}
if __name__=='__main__':print(json.dumps(run(),default=str,indent=2))
