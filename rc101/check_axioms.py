"""Fail closed if printed axiom declarations are missing or nonstandard."""
import re,sys,pathlib
allowed={'propext','Classical.choice','Quot.sound'}
for path, minimum in zip(sys.argv[1:],(46,8),strict=True):
    txt=pathlib.Path(path).read_text()
    if 'sorryAx' in txt: raise SystemExit(f'{path}: sorryAx')
    matches=re.findall(r"(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",txt)
    if len(matches)<minimum: raise SystemExit(f'{path}: {len(matches)} declarations < {minimum}')
    for match in matches:
        axioms={x.strip() for x in match.split(',') if x.strip()}
        if axioms-allowed: raise SystemExit(f'{path}: disallowed axioms {axioms-allowed}')
    print(f'{path}: {len(matches)} declarations, approved axioms only')
