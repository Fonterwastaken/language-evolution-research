"""Synthetic software smoke tests only; never used as empirical evidence."""
import csv, hashlib, io, json, pathlib, subprocess, tempfile
root=pathlib.Path(__file__).resolve().parents[1]
def invoke(script, raw, original_hash, *args):
    with tempfile.TemporaryDirectory() as d:
        d=pathlib.Path(d); data=d/'data'; data.write_bytes(raw)
        pin=hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()
        code=d/'test.mjs'; code.write_text((root/script).read_text().replace(original_hash,pin))
        return json.loads(subprocess.check_output(['node',str(code),str(data),*args]))
for lang,sha in [('deu','6150b616a031acd3ac504d11be80a1a88d4c46c6'),('pol','e1d07d3f57fff636467b3a8e1d9e7884a4b156d5')]:
    lines=[]
    for i in range(60):
        w=f'noun{i:05d}'
        for form,case,num in [(w+'s','GEN','SG'),(w,'DAT','SG'),(w+'e','NOM','PL'),(w+'e','GEN','PL'),(w+'en','DAT','PL')]:
            tag=';'.join(["N",case]+(['MASC'] if lang=='deu' else [])+[num])
            lines.append('\t'.join([w,form,tag]))
    raw=('\n'.join(lines)+'\n').encode()
    old=invoke('morphology_full.mjs',raw,sha,lang)['full'];new=invoke('morphology_rc100.mjs',raw,sha,lang)['full']
    assert old['results']==new['results'] and new['n']==60
    assert sum(x[0] for x in new['uncertainty']['folds'])==60
    assert new['uncertainty']['B']==4000
    print(lang,'synthetic legacy/new predictions match; bootstrap ran')
buf=io.StringIO();w=csv.writer(buf);w.writerow(['T PL','H PL','verb','verb - factive/nonfactive','T - negation','GOLD <T,H>','verb - main semantic class_A','T - type of sentence_B','verb - tense_C','complement - tense_D'])
for i in range(60):w.writerow([f'premise {i}',f'hypothesis {i}',f'verb{i}',str(i%3==1),str(i%2),['C','E','N'][i%3],i%2,(i//2)%2,(i//3)%2,(i//4)%2])
raw=buf.getvalue().encode();sha='f652189e937875eae41e347e98209c968e616de3'
old=invoke('NLI_nested.mjs',raw,sha);new=invoke('NLI_rc100.mjs',raw,sha)
for name,c in zip(new['names'][:6],new['full'][:6]):assert c==sum(old['results'][name]['conf'],[])
assert new['n']==60 and new['B']==4000
print('NLI synthetic legacy/new predictions match; bootstrap/ablation ran')
