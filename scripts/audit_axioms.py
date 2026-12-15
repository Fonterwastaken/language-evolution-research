"""Check every declared theorem, with exact compiler axiom report names."""
from pathlib import Path
import re
allowed = {'propext','Classical.choice','Quot.sound'}
for files, audit, log in [(list(Path('Formal').glob('*.lean')), Path('Formal/Audit.lean'), Path('lean-axioms.log')), ([Path('rc101/lean/RC101Bridge.lean')], Path('rc101/lean/RC101Bridge.lean'), Path('rc101-axioms.log'))]:
    names=[]
    for p in files:
        if p.name=='Audit.lean': continue
        s=p.read_text()
        clean=re.sub(r'/\-.*?\-/', '', s, flags=re.S)
        clean=re.sub(r'--[^\n]*', '', clean)
        if re.search(r'\b(sorry|admit|axiom|unsafe|sorryAx)\b',clean): raise SystemExit(f'Forbidden escape in {p}')
        ns=re.search(r'^namespace (\w+)$',s,re.M).group(1)
        names += [ns+'.'+n for n in re.findall(r'^theorem (\w+)',s,re.M)]
    audited=re.findall(r'^#print axioms ([\w.]+)$',audit.read_text(),re.M)
    assert sorted(names)==sorted(audited), (names,audited)
    for name in names:
        m=re.search(r"'"+re.escape(name)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log.read_text())
        assert m, name
        axioms={a.strip() for a in (m.group(1) or '').split(',') if a.strip()}
        assert axioms<=allowed,(name,axioms)
    print(f'{len(names)} audited declarations in {log}')
