#!/usr/bin/env python3
"""Check source provenance, imports, statement selection, and Palomar file limits."""
from pathlib import Path
import hashlib,json,re,tomllib
root=Path(__file__).resolve().parents[1]
def digest(s):return hashlib.sha256(s).hexdigest()
manifest=json.loads((root/'provenance/source-migration.json').read_text())
sources={str(p.relative_to(root).with_suffix('')).replace('/','.'):p for p in root.rglob('*.lean') if not {'.lake','.git'}.intersection(p.relative_to(root).parts)}
for p in sources.values():
 s=p.read_text()
 assert not p.is_symlink(),p
 assert s.startswith('module\n'),p
 assert len(s.splitlines())<=10000,p
 if p.name!='Challenge.lean':
  assert not re.search(r'\b(sorry|sorryAx|admit|native_decide|implemented_by|unsafe)\b|^\s*axiom\b',s,re.M),p
for m in manifest['modules']:
 p=root/m['path'];s=p.read_text()
 assert digest(p.read_bytes())==m['ported_sha256'],p
 for e in reversed(m.get('compatibility_edits',[])):
  assert s.count(e['new'])==e.get('count',1),(p,e)
  s=s.replace(e['new'],e['old'],e.get('count',1))
 if m['converted']:
  s=s.removeprefix('module\n\n').removesuffix('\nend\n')
  wrapper='\n@[expose] public section\n\nset_option backward.isDefEq.respectTransparency false\nset_option backward.defeqAttrib.useBackward true\n'
  assert s.count(wrapper)==1,p
  s=s.replace(wrapper,'',1)
  s=re.sub(r'^public import (.+)$',r'import \1',s,flags=re.M)
 assert digest(s.encode())==m['source_sha256'],p
challenge=(root/'Challenge.lean').read_text();solution=(root/'Solution.lean').read_text()
assert len(challenge.splitlines())<=1000 and len(challenge.encode())<=100*1024
assert all(x.startswith('Mathlib.') for x in re.findall(r'^(?:public )?import (\S+)',challenge,re.M))
assert not re.search(r'^(?:public )?import Challenge\b',solution,re.M)
config=json.loads((root/'comparator.json').read_text());assert len(config['theorem_names'])==17
for n in config['theorem_names']:
 name=n.split('.')[-1]
 assert len(re.findall(r'^theorem '+name+r'\b',challenge,re.M))==1,n
 assert len(re.findall(r'^theorem '+name+r'\b',solution,re.M))==1,n
assert challenge.count('  sorry')==17
assert config['permitted_axioms']==['propext','Quot.sound','Classical.choice']
assert 'external_kernels' not in config and config['enable_nanoda'] is True
graph={m:re.findall(r'^(?:public )?import (\S+)',p.read_text(),re.M) for m,p in sources.items()}
for m,imports in graph.items():
 for i in imports:assert i in sources or i.startswith(('Mathlib.','Init.','Lean.','Std.')) or i in {'Init','Lean','Std'},(m,i)
def closure(m,seen=None):
 seen=set() if seen is None else seen
 if m in seen or m not in graph:return seen
 seen.add(m)
 for dep in graph[m]:closure(dep,seen)
 return seen
for name in ['Curvature','HullPoint','Family','Segment','Crooked','FourLevels','Index','Ball','Visual','Sticks','Lattice','Projection','Calvo','Harmonic']:
 assert 'Intrexagon.Universal' not in closure(name),name
assert len(closure('Poster'))==1654
roots=set(tomllib.loads((root/'lakefile.toml').read_text())['lean_lib'][0]['roots'])
assert roots==set(sources)-{'Challenge','Solution'},roots.symmetric_difference(set(sources)-{'Challenge','Solution'})
print(f'PASS: {len(sources)} Lean modules; {len(manifest["modules"])} source hashes reconstructed; 17 standalone endpoints; all file limits and corollary import boundaries satisfied.')
