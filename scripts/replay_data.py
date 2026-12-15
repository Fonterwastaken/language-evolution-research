"""Download pinned public Git blobs, verify bytes and reproduce recorded outputs."""
import csv, hashlib, json, os, pathlib, subprocess, tempfile, urllib.request
root=pathlib.Path(__file__).resolve().parents[1]
with tempfile.TemporaryDirectory() as work:
    for row in csv.DictReader((root/'SOURCE_HASHES.tsv').open(),delimiter='\t'):
        repo=row['repository']; sha=row['verified_git_blob_sha1']; name=repo.split('/')[-1]
        headers={'Accept':'application/vnd.github.raw+json','User-Agent':'RC97-reproducibility'}
        if os.getenv('GITHUB_TOKEN'):headers['Authorization']='Bearer '+os.environ['GITHUB_TOKEN']
        request=urllib.request.Request('https://api.github.com/repos/'+repo+'/git/blobs/'+sha,headers=headers)
        with urllib.request.urlopen(request,timeout=120) as res: raw=res.read()
        assert len(raw)==int(row['bytes']), (repo,len(raw))
        assert hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()==sha, repo
        path=pathlib.Path(work)/name;path.write_bytes(raw)
        args=['node',str(root/('morphology_full.mjs' if name in ('deu','pol') else 'NLI_nested.mjs')),str(path)]
        if name in ('deu','pol'):args.append(name)
        actual=json.loads(subprocess.check_output(args,cwd=root))
        if name in ('deu','pol'):
            for record in csv.DictReader((root/'morphology_full_results.csv').open()):
                if record['lang']!=name:continue
                entry=actual[record['scope']]['results'][record['model']+'|'+record['stratum']]
                assert entry['n']==int(record['n'])
                assert [v[1] for v in entry['maskCounts']]==[int(record['correct_'+k]) for k in ('01','23','02','13','03','12')]
        else:
            assert actual==json.loads((root/'nli_results.json').read_text()), 'NLI result mismatch'
        print(repo,'source and recorded results match')
