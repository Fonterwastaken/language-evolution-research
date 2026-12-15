"""Independent speaker-commitment diagnostic (not a replication of Polish NLI).
Fetches a pinned public source, verifies git identity, reports only aggregates.
No raw text/annotations redistributed. Group-held-out verbs; independent context
ratings are input annotations, not automatically available text features.
"""
import csv, hashlib, io, json, math, random, urllib.request
from collections import defaultdict, Counter
from pathlib import Path
COMMIT='14ea91f56e3575b011d28fca5c37a1f5e92769b7'
BLOB='2888245bbbd955279d55be614e05b348bce1949c'
URL=f'https://raw.githubusercontent.com/mcdm/CommitmentBank/{COMMIT}/CommitmentBank-items.csv'

def solve(A,b):
    n=len(b);M=[r[:]+[v] for r,v in zip(A,b)]
    for i in range(n):
        j=max(range(i,n),key=lambda j:abs(M[j][i])); M[i],M[j]=M[j],M[i]
        v=M[i][i];assert abs(v)>1e-10
        M[i]=[x/v for x in M[i]]
        for j in range(n):
            if i==j:continue
            v=M[j][i]
            M[j]=[x-v*y for x,y in zip(M[j],M[i])]
    return [r[-1] for r in M]

def fit_predict(X,y,train,test):
    d=len(X[0]);A=[[0.0]*d for _ in range(d)];b=[0.0]*d
    for i in train:
        x=X[i]
        for j in range(d):
            b[j]+=x[j]*y[i]
            for k in range(d):A[j][k]+=x[j]*x[k]
    for j in range(1,d):A[j][j]+=1.0 # fixed ridge penalty, no tuning on held-out data
    w=solve(A,b)
    return {i:max(-3.,min(3.,sum(a*b for a,b in zip(w,X[i])))) for i in test}

def metrics(y,p,inds=None):
    if inds is None:inds=list(range(len(y)))
    return {'mae':sum(abs(y[i]-p[i]) for i in inds)/len(inds),'rmse':math.sqrt(sum((y[i]-p[i])**2 for i in inds)/len(inds))}

def main():
    data=urllib.request.urlopen(URL,timeout=60).read()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==BLOB,'source identity mismatch'
    allrows=list(csv.DictReader(io.StringIO(data.decode('utf-8-sig'))));rows=[]
    for r in allrows:
        try: y=float(r['Mean']); ctx=float(r['mean.noTarget'])
        except (ValueError,TypeError):continue
        if not math.isfinite(y) or not math.isfinite(ctx) or r['factive'].lower() not in ('yes','no') or not r['Verb']:continue
        rows.append((r['uID'],r['Verb'].lower(),r['Embedding'],r['genre'],r['factive'].lower()=='yes',ctx,y))
    assert len({r[0] for r in rows})==len(rows)
    assert all(-3<=r[5]<=3 and -3<=r[6]<=3 for r in rows)
    y=[r[6] for r in rows];groups=defaultdict(list)
    for i,r in enumerate(rows):groups[r[1]].append(i)
    cats=sorted(set(r[2] for r in rows))
    # Fixed feature vocabulary is label-free; category values are documented source fields.
    configs={'mean':(), 'factive':('f',),'context_rating':('c',),'embedding':('e',),'factive_context':('f','c'),'factive_embedding':('f','e'),'context_embedding':('c','e'),'full':('f','c','e')}
    X={name:[[1.]+([float(r[4])] if 'f' in flags else [])+([r[5]] if 'c' in flags else [])+([float(r[2]==x) for x in cats[1:]] if 'e' in flags else []) for r in rows] for name,flags in configs.items()}
    runs=[];fixed=None
    for seed in range(20):
        keys=sorted(groups);random.Random(1040+seed).shuffle(keys)
        folds=[set(keys[j::5]) for j in range(5)]
        predictions={name:{} for name in X}
        for f in folds:
            test=[i for k in f for i in groups[k]];train=[i for k in groups if k not in f for i in groups[k]]
            assert set(rows[i][1] for i in train).isdisjoint(rows[i][1] for i in test)
            for name in X:predictions[name].update(fit_predict(X[name],y,train,test))
        assert all(len(p)==len(y) for p in predictions.values())
        runs.append({name:metrics(y,p) for name,p in predictions.items()})
        if seed==0: fixed=predictions
    comparisons=[('full','context_embedding'),('full','factive_embedding'),('full','mean'),('factive','context_rating')]
    boot={};rng=random.Random(3104);keys=sorted(groups)
    for a,b in comparisons:
        ds=[]
        for _ in range(2000):
            inds=[i for k in rng.choices(keys,k=len(keys)) for i in groups[k]]
            ds.append(metrics(y,fixed[a],inds)['mae']-metrics(y,fixed[b],inds)['mae'])
        ds.sort();vals=[r[a]['mae']-r[b]['mae'] for r in runs]
        boot[f'{a}_minus_{b}']={'fixed_delta_mae':runs[0][a]['mae']-runs[0][b]['mae'],'conditional_group_bootstrap95':[ds[49],ds[1949]],'repeated_split_mean':sum(vals)/len(vals),'repeated_split_range':[min(vals),max(vals)]}
    genres={}
    for genre in sorted(set(r[3] for r in rows)):
        test=[i for i,r in enumerate(rows) if r[3]==genre];train=[i for i,r in enumerate(rows) if r[3]!=genre]
        if train and test:genres[genre]={'n':len(test),'metrics':{name:metrics(y,fit_predict(X[name],y,train,test),test) for name in X}}
    out={'source':{'commit':COMMIT,'git_blob':BLOB,'sha256':hashlib.sha256(data).hexdigest(),'citation':'de Marneffe, Simons & Tonhauser 2019, The CommitmentBank: Investigating projection in naturally occurring discourse'},'total_rows':len(allrows),'complete_cases':len(rows),'excluded':len(allrows)-len(rows),'verb_groups':len(groups),'embedding_counts':dict(Counter(r[2] for r in rows)),'genre_counts':dict(Counter(r[3] for r in rows)),'factive_counts':dict(Counter(str(r[4]) for r in rows)),'mean_metrics_over_20_repeated_verb_splits':{name:{metric:sum(r[name][metric] for r in runs)/len(runs) for metric in ('mae','rmse')} for name in X},'comparisons':boot,'leave_genre_out_not_verb_disjoint':genres,'scope':'English projection ratings; exploratory diagnostic, not replication of Polish NLI or testing semantic acquisition. Context ratings and factivity are supplied annotations. Cluster bootstrap conditional on fixed predictions, not full training uncertainty. 20 refits measure split sensitivity, not population CI.'}
    Path('rc104/commitmentbank_results.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
