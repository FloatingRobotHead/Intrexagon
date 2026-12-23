#!/usr/bin/env python3
"""Check module limits and reconstruct the preserved baseline source bodies."""
from pathlib import Path
import hashlib,json,re

root=Path(__file__).resolve().parents[1]
manifest=json.loads((root/'provenance/module-migration.json').read_text())
edits=json.loads((root/'provenance/compatibility-edits.json').read_text())
sources=[p for p in root.rglob('*.lean') if not {'.lake','.git'}.intersection(p.relative_to(root).parts)]
for p in sources:
    assert not p.is_symlink(),p
    s=p.read_text()
    assert s.startswith('module\n'),p
    assert len(s.splitlines())<=10000,p
for m in manifest['modules']:
    p=root/(m['module'].replace('.','/')+'.lean')
    s=p.read_text()
    start=re.search(r'^/-! ## .+ -/\nsection\n',s,re.M).start()
    body=s[start:-len('end\n')]
    for edit in reversed(edits):
        if edit['file']==str(p.relative_to(root)):
            assert body.count(edit['new'])==1,(p,edit)
            body=body.replace(edit['new'],edit['old'])
    assert hashlib.sha256(body.encode()).hexdigest()==m['body_sha256'],p
challenge=(root/'Challenge.lean').read_text()
solution=(root/'Solution.lean').read_text()
assert len(challenge.splitlines())<300 and len(challenge.encode())<32*1024
assert all(x.startswith('Mathlib.') for x in re.findall(r'^public import (.+)$',challenge,re.M))
# Statement equality for all seven endpoints is checked by Lake Comparator.
assert 'public import Intrexagon.Corollaries.Universal' in solution
assert not re.search(r'\bsorry\b', solution)
config=json.loads((root/'comparator.json').read_text())
assert len(config['theorem_names']) == 7
for p in (root/'Intrexagon').rglob('*.lean'):
    assert not re.search(r'\b(sorry|sorryAx)\b',p.read_text()),p
    assert not re.search(r'MO202487|not_homeomorphic_knot',p.read_text()),p
assert not re.search(r'^.*\bimport Challenge\b',solution,re.M)
print(f'PASS: {len(sources)} Lean files, maximum {max(len(p.read_text().splitlines()) for p in sources)} lines; original main-theorem source bodies match baseline after reversing {len(edits)} recorded compatibility edits.')
