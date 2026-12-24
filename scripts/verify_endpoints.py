#!/usr/bin/env python3
"""Export the selected statements and run Comparator plus verified con-ron.

Run after scripts/rebuild.py using `lake env python3 scripts/verify_endpoints.py`.
Pass --no-sandbox only where bubblewrap network namespaces are unavailable.
Such a local check is not Palomar's protected mechanical preflight.
"""
import argparse,hashlib,json,os,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--no-sandbox',action='store_true')
a=p.parse_args();root=Path(__file__).resolve().parents[1]
out=root/'.lake/endpoint-check';out.mkdir(parents=True,exist_ok=True)
cfg=json.loads((root/'comparator.json').read_text())
cfg.pop('enable_nanoda',None)
cfg['external_kernels']={'con-ron':['con-ron','--verified','--jobs=2']}
(out/'comparator.json').write_text(json.dumps(cfg,indent=2)+'\n')
objects=root/'.lake/palomar-check/objects'
build=json.loads((objects.parent/'build.json').read_text())
records={r['module']:r for r in build}
for source in root.rglob('*.lean'):
 if {'.lake','.git'}.intersection(source.relative_to(root).parts):continue
 module=str(source.relative_to(root).with_suffix('')).replace('/','.')
 record=records.get(module)
 if record is None or record['exit']!=0 or record['source_sha256']!=hashlib.sha256(source.read_bytes()).hexdigest():
  raise SystemExit(f'Fresh successful build required for {module}')
env=os.environ.copy();env['LEAN_PATH']=str(objects)+os.pathsep+env.get('LEAN_PATH','')
extras=['Quot','Quot.mk','Quot.lift','Quot.ind',*cfg['permitted_axioms'],'Nat.add','Nat.sub','Nat.mul','Nat.pow','Nat.gcd','Nat.div','Nat.mod','Nat.beq','Nat.ble','Nat.land','Nat.lor','Nat.xor','Nat.shiftLeft','Nat.shiftRight','String.ofList','Char.ofNat','List','eagerReduce','Nat','String','String.mk','Char','optParam','autoParam','semiOutParam','outParam']
result={'sandboxed':not a.no_sandbox,'endpoints':cfg['theorem_names'],'exports':{}}
for module in ['Challenge','Solution']:
 target=out/(module.lower()+'.ndjson');start=time.monotonic()
 with target.open('w') as f,(out/(module.lower()+'-export.log')).open('w') as log:
  subprocess.run(['leanexport',module,'--',*cfg['theorem_names'],*extras],cwd=root,env=env,stdout=f,stderr=log,check=True)
 with target.open('rb') as f:h=hashlib.file_digest(f,'sha256').hexdigest()
 result['exports'][module]={'bytes':target.stat().st_size,'sha256':h,'seconds':round(time.monotonic()-start,3)}
 print(module,result['exports'][module],flush=True)
cmd=['lake','comparator','--config',str(out/'comparator.json'),'--challenge-from-export',str(out/'challenge.ndjson'),'--solution-from-export',str(out/'solution.ndjson')]
if a.no_sandbox:cmd.append('--inadvisably-no-sandbox')
start=time.monotonic()
with (out/'comparator.log').open('w') as log:
 proc=subprocess.run(cmd,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT)
result['comparator_exit']=proc.returncode;result['comparator_seconds']=round(time.monotonic()-start,3)
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print((out/'comparator.log').read_text()[-10000:],flush=True)
raise SystemExit(proc.returncode)
