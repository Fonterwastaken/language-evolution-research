"""Replay pinned RC100 raw data; fail on identity or reference mismatch."""
import csv, hashlib, json, math, os, pathlib, subprocess, tempfile, urllib.request
root = pathlib.Path(__file__).resolve().parents[1]
expected = json.loads((root / 'RC100_results.json').read_text())
def compare(actual, target, key=''):
    if isinstance(target, dict):
        for k,v in target.items(): compare(actual[k],v,key+'.'+k)
    elif isinstance(target,list):
        assert len(actual)==len(target),key
        for i,(a,t) in enumerate(zip(actual,target)): compare(a,t,f'{key}[{i}]')
    elif isinstance(target,float): assert math.isclose(actual,target,rel_tol=0,abs_tol=1e-12),(key,actual,target)
    else: assert actual==target,(key,actual,target)
with tempfile.TemporaryDirectory() as work:
    for row in csv.DictReader((root/'SOURCE_HASHES.tsv').open(),delimiter='\t'):
        repo=row['repository']; sha=row['verified_git_blob_sha1']; name=repo.split('/')[-1]
        headers={'Accept':'application/vnd.github.raw+json','User-Agent':'RC100-reproducibility'}
        if os.getenv('GITHUB_TOKEN'): headers['Authorization']='Bearer '+os.environ['GITHUB_TOKEN']
        req=urllib.request.Request('https://api.github.com/repos/'+repo+'/git/blobs/'+sha,headers=headers)
        with urllib.request.urlopen(req,timeout=120) as res: raw=res.read()
        assert len(raw)==int(row['bytes']) and hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()==sha,repo
        path=pathlib.Path(work)/name;path.write_bytes(raw)
        if name in ('deu','pol'):
            actual=json.loads(subprocess.check_output(['node',str(root/'morphology_rc100.mjs'),str(path),name]))['full']
            compare({'n':actual['n'],**actual['uncertainty']},expected[name],name)
            for record in csv.DictReader((root/'morphology_full_results.csv').open()):
                if record['lang']!=name or record['scope']!='full': continue
                entry=actual['results'][record['model']+'|'+record['stratum']]
                assert entry['n']==int(record['n'])
                assert [v[1] for v in entry['maskCounts']]==[int(record['correct_'+k]) for k in ('01','23','02','13','03','12')]
        else:
            actual=json.loads(subprocess.check_output(['node',str(root/'NLI_rc100.mjs'),str(path)]))
            compare(actual,expected['nli'],'nli')
            for name,conf in zip(actual['names'][:6],actual['full'][:6]):
                assert conf==sum(json.loads((root/'nli_results.json').read_text())['results'][name]['conf'],[])
        print(repo,'identity, counts and RC100 bootstrap replay match')
