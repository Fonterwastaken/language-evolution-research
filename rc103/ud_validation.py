"""Exploratory external-corpus diagnostic, not a human transmission test.
Only aggregate statistics are stored; source treebanks are fetched at fixed commits.
"""
from collections import Counter,defaultdict
from pathlib import Path
import hashlib,json,math,random,subprocess,tempfile

ROOT=Path(__file__).resolve().parents[1]
SOURCES={
 'de':('UD_German-GSD','02f0333fe0a87d4faa83a6352ad5b2b4a1c8b991','de_gsd'),
 'pl':('UD_Polish-LFG','9a0be46202ce87f0a507f427c52594c863a197e2','pl_lfg')}
PAIRS=[('Gen:Sing','Dat:Sing'),('Nom:Plur','Gen:Plur'),('Nom:Sing','Nom:Plur')]

def edit(lemma,form):
 i=0
 while i<min(len(lemma),len(form)) and lemma[i]==form[i]:i+=1
 return str(len(lemma)-i)+':'+form[i:]

def parse(paths):
 forms=defaultdict(Counter); blocks={500:[],2000:[]}; token_count=0; hashes={}
 for path in paths:
  blob=path.read_bytes();hashes[path.name]={'bytes':len(blob),'sha256':hashlib.sha256(blob).hexdigest()}
  local=0; pending={k:set() for k in blocks}
  for line in blob.decode('utf-8').splitlines():
   if not line or line.startswith('#'):continue
   a=line.split('\t')
   if len(a)!=10 or not a[0].isdigit():continue
   token_count+=1;local+=1
   if a[3]=='NOUN' and a[1]!='_' and a[2]!='_':
    feat=dict(x.split('=',1) for x in a[5].split('|') if '=' in x)
    if feat.get('Case') in ('Nom','Gen','Dat','Acc','Ins','Loc','Voc') and feat.get('Number') in ('Sing','Plur'):
     lemma=a[2].casefold();cell=feat['Case']+':'+feat['Number'];key=(lemma,cell)
     forms[key][a[1].casefold()]+=1
     for k in blocks:pending[k].add(key)
   for k in blocks:
    if local%k==0:blocks[k].append(pending[k]);pending[k]=set()
  # Exclude incomplete trailing blocks to fix block size.
 return forms,blocks,token_count,hashes

def dominant(c):return sorted(c,key=lambda x:(-c[x],x))[0]

def choose(c):return sorted(c,key=lambda x:(-c[x],x))[0]

def score(rows,group_len,seed):
 # Rows consist of one dominant realization per lemma and cell; one lemma appears once per directed pair.
 # No target/test form is used to fit a prediction distribution.
 groups=defaultdict(list)
 for r in rows:groups[r[0][-group_len:]].append(r)
 if len(groups)<5:return None
 rng=random.Random(seed); ordered=sorted(groups);rng.shuffle(ordered);ordered.sort(key=lambda g:-len(groups[g]));loads=[0]*5;folds=[[] for _ in loads]
 for g in ordered:
  idx=min(range(5),key=lambda i:loads[i]);folds[idx].extend(groups[g]);loads[idx]+=len(groups[g])
 out=[]
 for i,test in enumerate(folds):
  train=[r for j,f in enumerate(folds) if i!=j for r in f]
  assert not ({r[0][-group_len:] for r in test}&{r[0][-group_len:] for r in train})
  global_counts=Counter(r[2] for r in train);suffix=defaultdict(Counter);cue=defaultdict(Counter)
  for lemma,src,tgt in train:
   for k in (1,2,3):suffix[(k,lemma[-k:])][tgt]+=1;cue[(k,lemma[-k:],src)][tgt]+=1
   cue[(0,'',src)][tgt]+=1
  vocab=sorted(global_counts);den=len(train)+len(vocab)+1
  for lemma,src,tgt in test:
   # Fixed hierarchical backoff: no tuning on held-out lemmas.
   base=next((suffix[k,lemma[-k:]] for k in (3,2,1) if sum(suffix[k,lemma[-k:]].values())>=5),global_counts)
   augmented=next((cue[k,lemma[-k:] if k else '',src] for k in (3,2,1,0) if sum(cue[k,lemma[-k:] if k else '',src].values())>=5),None)
   # Additive smoothing of all counts, including one explicit novel class. For prediction, only known edits can be chosen.
   def prob(c,t):return (c[t]+5*(global_counts[t]+1)/den)/(sum(c.values())+5)
   b=choose(base);a=b if augmented is None else choose(augmented)
   out.append((lemma[-group_len:],int(b==tgt),int(a==tgt),-math.log(prob(base,tgt)), -math.log(prob(base if augmented is None else augmented,tgt))))
 n=len(out);acc0=sum(r[1] for r in out)/n;acc1=sum(r[2] for r in out)/n
 res={'n':n,'groups':len(groups),'fold_sizes':loads,'base_accuracy':acc0,'augmented_accuracy':acc1,'delta':acc1-acc0,'base_logloss':sum(r[3] for r in out)/n,'augmented_logloss':sum(r[4] for r in out)/n}
 if seed==103 and group_len==5:
  g=defaultdict(list)
  for a,b,c,*_ in out:g[a].append(c-b)
  totals=[(sum(v),len(v)) for v in g.values()];randomizer=random.Random(103000);draws=[]
  for _ in range(2000):
   z=[randomizer.choice(totals) for _ in totals];draws.append(sum(a for a,b in z)/sum(b for a,b in z))
  draws.sort();res['conditional_cluster_percentiles']=[draws[49],draws[1949]]
 return res

def exposure(rows,forms,blocks,source,target):
 eligible={r[0] for r in rows};out={}
 for size,bs in blocks.items():
  n=len(bs);marg1=Counter();marg2=Counter();joint=Counter()
  for block in bs:
   x={l for l,c in block if c==source and l in eligible};y={l for l,c in block if c==target and l in eligible};marg1.update(x);marg2.update(y);joint.update(x&y)
  vals=[(marg1[l]/n,marg2[l]/n,joint[l]/n) for l in eligible] if n else []
  if vals:out[str(size)]={'blocks':n,'lemmas':len(vals),'mean_p_source':sum(a for a,b,c in vals)/len(vals),'mean_p_target':sum(b for a,b,c in vals)/len(vals),'mean_joint':sum(c for a,b,c in vals)/len(vals),'mean_joint_minus_product':sum(c-a*b for a,b,c in vals)/len(vals),'fraction_both_seen_same_block':sum(c>0 for a,b,c in vals)/len(vals)}
 return out

def run():
 results={}
 with tempfile.TemporaryDirectory() as d:
  for lang,(repo,commit,prefix) in SOURCES.items():
   loc=Path(d)/lang;loc.mkdir();subprocess.run(['git','init','-q',str(loc)],check=True);subprocess.run(['git','-C',str(loc),'fetch','--depth=1',f'https://github.com/UniversalDependencies/{repo}.git',commit],check=True);subprocess.run(['git','-C',str(loc),'checkout','--detach','FETCH_HEAD'],check=True)
   got=subprocess.check_output(['git','-C',str(loc),'rev-parse','HEAD'],text=True).strip();assert got==commit
   paths=[loc/f'{prefix}-ud-{s}.conllu' for s in ('train','dev','test')];assert all(p.is_file() for p in paths)
   forms,blocks,nt,hashes=parse(paths);pair_results={}
   for source,target in PAIRS:
    lems=sorted({l for l,c in forms if c==source and (l,target) in forms})
    rows=[(l,edit(l,dominant(forms[l,source])),edit(l,dominant(forms[l,target]))) for l in lems]
    if len(rows)<30:pair_results[source+'->'+target]={'n':len(rows),'status':'insufficient paired lemmas'};continue
    runs={str(k):[score(rows,k,seed) for seed in [103,104,105]] for k in [3,5,7]}
    pair_results[source+'->'+target]={'n':len(rows),'source_more_frequent':sum(sum(forms[l,source].values())>sum(forms[l,target].values()) for l in lems),'runs':runs,'block_exposure':exposure(rows,forms,blocks,source,target)}
   results[lang]={'source':repo,'commit':commit,'tokens':nt,'unique_noun_cells':len(forms),'files':hashes,'pairs':pair_results}
   print(lang,nt,[(k,v['n'],[(s,[round(z['delta'],5) if z else None for z in a]) for s,a in v.get('runs',{}).items()]) for k,v in pair_results.items()],flush=True)
 (ROOT/'rc103'/'ud_results.json').write_text(json.dumps(results,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':run()
