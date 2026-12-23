import subprocess,json,pathlib,hashlib,time,argparse
parser=argparse.ArgumentParser(description="Export the selected endpoints and replay them in three kernels.")
parser.add_argument("--no-sandbox", action="store_true", help="Use export-only comparison without bubblewrap; not a protected Palomar preflight.")
args=parser.parse_args()
root=pathlib.Path(__file__).resolve().parents[1]; out=root/'.lake/eight-audit'
out.mkdir(parents=True,exist_ok=True)
cfg=json.loads((root/'comparator.json').read_text())
cfg['external_kernels']={'con-leche':['con-leche','--verified','--jobs=2'],'con-ron':['con-ron','--verified','--jobs=2']}
(out/'comparator.json').write_text(json.dumps(cfg,indent=2)+'\n')
extras=['Quot','Quot.mk','Quot.lift','Quot.ind',*cfg['permitted_axioms'],'Nat.add','Nat.sub','Nat.mul','Nat.pow','Nat.gcd','Nat.div','Nat.mod','Nat.beq','Nat.ble','Nat.land','Nat.lor','Nat.xor','Nat.shiftLeft','Nat.shiftRight','String.ofList','Char.ofNat','List','eagerReduce','Nat','String','String.mk','Char','optParam','autoParam','semiOutParam','outParam']
result={}
for module in ['Challenge','Solution']:
 p=out/(module.lower()+'.ndjson'); start=time.monotonic()
 with p.open('w') as f, (out/(module.lower()+'-export.log')).open('w') as log:
  subprocess.run(['lake','env','leanexport',module,'--',*cfg['theorem_names'],*extras],stdout=f,stderr=log,check=True)
 result[module]={'bytes':p.stat().st_size,'sha256':hashlib.file_digest(p.open('rb'),'sha256').hexdigest(),'seconds':time.monotonic()-start}
 print(module,result[module],flush=True)
(out/'exports.json').write_text(json.dumps(result,indent=2)+'\n')

command=['lake','comparator','--config',str(out/'comparator.json'),
 '--challenge-from-export',str(out/'challenge.ndjson'),
 '--solution-from-export',str(out/'solution.ndjson')]
if args.no_sandbox: command.append('--inadvisably-no-sandbox')
subprocess.run(command,cwd=root,check=True)
