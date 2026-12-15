from pathlib import Path
import re, sys
ROOT = Path(__file__).resolve().parents[1]
modules = sorted(p for p in (ROOT/'Formal').glob('*.lean') if p.name!='Audit.lean')
expected=[]
for p in modules:
    source=p.read_text()
    stripped=re.sub(r'/\-.*?\-/', '', source, flags=re.S)
    stripped=re.sub(r'--[^\n]*', '', stripped)
    if re.search(r'\b(sorry|admit|axiom|unsafe|sorryAx)\b',stripped):
        sys.exit(f'Forbidden proof escape in {p.name}')
    ns=re.search(r'^namespace (\w+)$',source,re.M).group(1)
    expected.extend(f'{ns}.{m}' for m in re.findall(r'^theorem (\w+)',source,re.M))
root=(ROOT/'Formal.lean').read_text()
for p in modules:
    if f'import Formal.{p.stem}' not in root:
        sys.exit(f'Missing root import {p.stem}')
audit=(ROOT/'Formal/Audit.lean').read_text()
actual=re.findall(r'^#print axioms ([\w.]+)$',audit,re.M)
if actual!=expected:
    sys.exit('Audit theorem list differs from source declarations')
print(f'Source gate: {len(expected)} theorem declarations, {len(modules)} modules, exact audit coverage. Not compilation.')
if len(sys.argv)>1:
    log=Path(sys.argv[1]).read_text()
    allowed={'propext','Classical.choice','Quot.sound'}
    for name in expected:
        match=re.search(r"'"+re.escape(name)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
        if not match:
            sys.exit(f'Missing compiler axiom report for {name}')
        axioms={a.strip() for a in (match.group(1) or '').split(',') if a.strip()}
        if axioms-allowed:
            sys.exit(f'Unexpected axioms in {name}: {axioms-allowed}')
    print(f'Compiler axiom reports checked for all {len(expected)} declarations.')
