#!/usr/bin/env python3
"""Check the source-only archive. Invoke under lake env with Lean and Mathlib 4.35.0."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, tempfile

root=Path(__file__).resolve().parent
src=root/'proof'
envlibs=[str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
if list(src.rglob('*.olean')):sys.exit('Unexpected project object in proof/')
os.chdir(src)
def run(args,env=None):
    subprocess.run(args,check=True,env=env)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def manifest(p):
    for line in p.read_text().splitlines():
        h,fn=line.split('  ',1)
        if digest(root/fn)!=h:
            sys.exit('Digest mismatch for '+fn)
if (root/'SHA256SUMS').exists():manifest(root/'SHA256SUMS')
manifest(root/'Upstream-SHA256.txt')
version=subprocess.check_output(['lean','--version'],text=True).strip()
print(version,flush=True)
if 'version 4.35.0,' not in version:sys.exit('Expected Lean 4.35.0')
roots=json.loads((root/'roots.json').read_text())
graph=json.loads((root/'modules.json').read_text())
files={p.relative_to(src).with_suffix('').as_posix().replace('/','.'):p for p in src.rglob('*.lean')}
if set(files)!=set(graph):sys.exit('Source file list differs from module index')
order=[]
visiting=set()
def visit(m):
    if m in order:return
    if m in visiting:sys.exit('Cycle at '+m)
    visiting.add(m)
    imports=re.findall(r'^(?:(?:public|private|meta) )*import (\w+(?:\.\w+)*)\s*$',files[m].read_text(),re.M)
    deps=sorted(i for i in imports if i in files)
    if deps!=graph[m]:sys.exit('Import mismatch at '+m)
    for i in deps:visit(i)
    order.append(m)
for m in ["RoundCenter","AtomicLower",*roots]:visit(m)
if set(order)!=set(files):sys.exit('Unreachable source module')
selected=[k for k in ('geometry','upper','profile') if '--'+k in sys.argv]
if len(selected)>1:sys.exit('Choose at most one subsystem')
mode=selected[0] if selected else 'full'
runner={'geometry':'GeoReplay.lean','upper':'UpperReplay.lean','profile':'ProfileReplay.lean','full':'Replay.lean'}[mode]
def load_order(prefix):
    part=(root/(prefix+'-order.txt')).read_text().splitlines()
    seen=set()
    libraries=set()
    for m in part:
        deps=re.findall(r'^(?:(?:public|private|meta) )*import (\w+(?:\.\w+)*)\s*$',files[m].read_text(),re.M)
        if m in seen or not seen.issuperset(graph[m]):sys.exit('Dependency order error '+m)
        libraries.update(i for i in deps if i not in graph)
        seen.add(m)
    if prefix!='profile' and sorted(libraries)!=(root/(prefix+'-lib.txt')).read_text().splitlines():
        sys.exit('Library mismatch '+prefix)
    return part
parts={'geometry':load_order('geo'),'upper':load_order('upper'),'profile':load_order('profile')}
if not set(parts['geometry'])<=set(parts['upper']):sys.exit('Geometry inclusion failed')
bridge=['ThomsonConclusion']
if set(parts['upper']+parts['profile']+bridge)!=set(order):sys.exit('Coverage failed')
if mode!='full':order=parts[mode]
if '--list' in sys.argv:
    print(*order,sep='\n')
    sys.exit()
if '--structural' in sys.argv:
    print('Verified source graph and manifests.',len(order),'modules. No proofs checked.')
    sys.exit()
audited={'AtlasGlobeFinish': 3, 'AtomicImportedProof': 11, 'GeoDeepAudit': 25, 'GeoGreenHalf': 1, 'GeoGreenLocal': 1, 'GeoGreenSky': 1, 'ThomsonConclusion': 6}
def check_output(m,audit):
    targets=set(re.findall(r'^#print axioms (\S+)',files[m].read_text(),re.M))
    reports=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",audit,re.M)
    found={n for n,_ in reports}
    if found!=targets or len(found)!=audited[m]:
        sys.exit('Missing audit output '+str(targets-found))
    axioms={item.strip() for _,a in reports for item in a.split(',')}
    if axioms-{'Classical.choice','Quot.sound','propext'}:sys.exit(str(axioms))
    print('Checked',len(found),'dependency reports.',sorted(axioms),flush=True)
with tempfile.TemporaryDirectory() as temp:
    obj=Path(temp)
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([temp]+envlibs)
    env.setdefault('LEAN_NUM_THREADS','1')
    for i,m in enumerate(order,1):
        f=files[m].relative_to(src)
        output=obj/f.with_suffix('.olean')
        output.parent.mkdir(parents=True,exist_ok=True)
        extra=['-DautoImplicit=false','-DrelaxedAutoImplicit=false'] if m.startswith('SphericalCrystallization.External.') or m=='SphericalCrystallization.FastIntervals' else ['-DwarningAsError=true']
        args=['lean',*extra,'-o',str(output),str(f)]
        print(i,len(order),m,flush=True)
        if m not in audited:
            run(args,env)
        else:
            p=subprocess.run(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            print(p.stdout,flush=True)
            p.check_returncode()
            check_output(m,p.stdout)
    run(['lean','--run',str(root/'Census.lean'),*order],env)
    if '--separate' in sys.argv:
        for m in order:run(['leanchecker','-v',m],env)
    elif '--split' in sys.argv and mode=='full':
        run(['lean','--run',str(root/'ProfileReplay.lean'),*parts['profile']],env)
        run(['lean','--run',str(root/'UpperReplay.lean'),*parts['upper']],env)
        for m in bridge:run(['leanchecker','-v',m],env)
    else:run(['lean','--run',str(root/runner),*order],env)
    if mode=='full':run(['lean','--run',str(root/'KernelJoin.lean')],env)
    print('Clean source verification finished.')
