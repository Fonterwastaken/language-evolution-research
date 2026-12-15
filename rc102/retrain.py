"""Download only pinned public source blobs; save derived metrics, not raw corpora."""
import csv, hashlib, json, os, pathlib, subprocess, tempfile, urllib.request
root=pathlib.Path(__file__).resolve().parents[1]
output=root/'rc102'/'empirical_output';output.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory() as work:
    for r in csv.DictReader((root/'SOURCE_HASHES.tsv').open(),delimiter='\t'):
        repo=r['repository']; sha=r['verified_git_blob_sha1']; name=repo.split('/')[-1]
        headers={'Accept':'application/vnd.github.raw+json','User-Agent':'RC102-retraining'}
        if os.getenv('GITHUB_TOKEN'):headers['Authorization']='Bearer '+os.environ['GITHUB_TOKEN']
        req=urllib.request.Request('https://api.github.com/repos/'+repo+'/git/blobs/'+sha,headers=headers)
        with urllib.request.urlopen(req,timeout=120) as res: raw=res.read()
        assert len(raw)==int(r['bytes']) and hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()==sha,repo
        path=pathlib.Path(work)/name;path.write_bytes(raw)
        if name in ('deu','pol'):
            args=['node',str(root/'rc102/morphology_retrain.mjs'),str(path),name]
        else: args=['node',str(root/'rc102/nli_retrain.mjs'),str(path)]
        obj=json.loads(subprocess.check_output(args,cwd=root))
        (output/(name+'.json')).write_text(json.dumps(obj,indent=2)+'\n')
        if name in ('deu','pol'):
            # Original split replay is a regression against the exact RC100 all-stratum mask counts.
            base=obj['runs'][0]['full']; original=[x for x in csv.DictReader((root/'morphology_full_results.csv').open()) if x['lang']==name and x['scope']=='full']
            for row in original:
                observed=base[row['model']+'|'+row['stratum']]
                assert observed['n']==int(row['n'])
                assert [v[1] for v in observed['maskCounts']]==[int(row['correct_'+k]) for k in ('01','23','02','13','03','12')]
            for n in ('cue_transform','rule') if name=='deu' else ('cue_transform',):
                for l in (3,5,7):
                    ds=[r['full'][n+'|all']['delta'] for r in obj['runs'] if r['clusterLen']==l and r['seed']!=0]
                    print(name,n,'suffix',l,'runs',len(ds),'min/max',min(ds),max(ds),flush=True)
        else:
            for section in ('excludedGiantRepeatedCV','fixedGiantHoldoutTrainingBootstrap'):
                print(name,section,json.dumps(obj[section]['summary'],separators=(',',':')),flush=True)
        print(repo,'identity verified and retraining complete',flush=True)
