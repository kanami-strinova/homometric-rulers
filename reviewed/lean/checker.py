"""Fresh rebuild with local modules isolated by group. Python >= 3.10."""
import lzma, os, subprocess, hashlib, re, sys, tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent.parent
BASE = WORK/'AttentionCases'/'.local'
EXE = os.environ.get('LEAN_EXE',str(BASE/'lean-4.19.0-windows/bin/lean.exe') if BASE.is_dir() else 'lean')
LIB = Path(os.environ.get('MATHLIB4',BASE/'mathlib4-4.19.0')).resolve()
SUP = WORK/'HomometricAudit'/'.deps/.lake/build/lib/lean'
OK = {'propext','Classical.choice','Quot.sound'}
def context(cwd):
    paths=[cwd]
    if not os.environ.get('MATHLIB4'): paths.append(ROOT.parent/'Sumsets'/'.deps')
    if SUP.exists() and not os.environ.get("MATHLIB4"): paths.append(SUP)
    paths.extend([LIB/'.lake/build/lib/lean',*sorted((LIB/'.lake/packages').glob('*/.lake/build/lib/lean'))])
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)))
def invoke(work,*a):
    proc=subprocess.run([EXE,'-j2','-DwarningAsError=true',*a],cwd=work,env=context(work),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
    if proc.returncode or 'sorryAx' in proc.stdout:
        raise RuntimeError(' '.join(a)+'\n'+proc.stdout)
    return proc.stdout
def digest(s):return hashlib.sha256(s).hexdigest()
def certificate(folder,filename):
    if filename=='labels.bin':
        packed=b''.join((folder/(filename+'.xz.'+str(i))).read_bytes() for i in range(2))
        buf=lzma.decompress(packed)
        expect='33bff95fc0fd39c9df4e40f8f57f8fbfa92018c4a44b8ea350facf1c76246d17'
    else:
        buf=(folder/filename).read_bytes()
        expect='bd77ea36b969973c012f56a84238284f4c54afa4309bc35e01356a1c95fa898f'
    if digest(buf)!=expect: raise ValueError('wrong certificate '+filename)
    return buf
def sources(group):
    # Shared dependencies are kept once in the repository.
    folders=('Linear','FinitePriors','Measured') if group=='Measured' else (group,)
    files={}
    for g in folders:
        for p in sorted((ROOT/g).glob('*.lean')):
            if p.stem in files: raise ValueError('duplicate module '+p.stem)
            files[p.stem]=p.read_bytes()
    return dict(sorted(files.items()))

def build(group, jobs=3):
    work=Path(tempfile.mkdtemp(prefix='proofs-',dir=ROOT/'.cache'))
    print(group,work,flush=True)
    folder=ROOT/group
    if group=='Elimination':
        jobs=min(jobs,2)
        for filename in ['labels.bin','short.bin']:
            (work/filename).write_bytes(certificate(folder,filename))
    srcs=sources(group)
    if not srcs: raise ValueError('No modules in '+group)
    need={}
    for name,src in srcs.items():
        if re.search(rb'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx)\b',src):
            raise ValueError("Nonstandard token in "+name)
        (work/(name+'.lean')).write_bytes(src)
        need[name]=set(re.findall(r'^import\s+([A-Za-z0-9_]+)',src.decode('utf8'),re.M))&srcs.keys()
    version = subprocess.check_output([EXE,'--version'],text=True).strip()
    if 'version 4.19.0,' not in version: raise RuntimeError(version)
    def run(name):
        out=invoke(work,name+'.lean','-o',name+'.olean')
        lines=re.findall(r"'([^\n]+?)' depends on axioms: \[([^\]]*)\]",out)
        lines+=[(k,'') for k in re.findall(r"'([^\n]+?)' does not depend on any axioms",out)]
        if len(lines)!=srcs[name].count(b'#print axioms'): raise ValueError(name+' missing axiom reports\n'+out)
        for thm,deps in lines:
            extra=set(re.findall(r'[^,\s]+',deps))-OK
            if extra:raise RuntimeError((thm,extra))
        print('OK',group,name,len(lines),flush=True)
        return out,[thm for thm,_ in lines]
    record=[version,'-j2 -DwarningAsError=true','']
    done=set()
    names=set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done)<len(srcs):
            wave=[m for m in srcs if m not in done and need[m]<=done]
            if not wave:raise ValueError('dependency cycle')
            for m,(out,ths) in zip(wave,pool.map(run,wave)):
                record.extend([digest(srcs[m])+'  '+m+'.lean',out.strip()])
                names.update(ths)
                done.add(m)
    if not (ROOT/'Inspect.txt').is_file(): raise FileNotFoundError('Inspect.txt')
    program='\n'.join('import '+s for s in srcs)+'\n'+(ROOT/'Inspect.txt').read_text(encoding='utf8').replace('GROUPNAMES',', '.join(chr(96)+s for s in srcs))
    (work/'LedgerAudit.lean').write_text(program,encoding='utf8')
    out=invoke(work,'LedgerAudit.lean')
    record.append(out.strip())
    if 'CHECKED ' not in out: raise ValueError('Missing kernel audit')
    print(group,out.strip().splitlines()[-1],flush=True)
    if srcs!=sources(group):raise ValueError('sources changed during build')
    if group=='Elimination':
        for filename in ['labels.bin','short.bin']:
            if digest((work/filename).read_bytes())!=digest(certificate(folder,filename)):raise ValueError(filename)
        (work/'CorruptTest.lean').write_bytes((ROOT/'external'/'CorruptTest.lean').read_bytes())
        report=invoke(work,'CorruptTest.lean')
        if "'Chol.Packed.rejects' depends on axioms: [propext]" not in report:raise RuntimeError(report)
        print('Perturbed label detected.',flush=True)
    summary=f'PASS {group} {len(done)} modules, {len(names)} distinct explicit checks'
    print(summary,flush=True)
    record.append(summary)
    (ROOT/'replay'/(group+'.txt')).write_text('\n'.join(record)+'\n',encoding='utf8')
    (ROOT/'.cache'/(group+'.path')).write_text(str(work),encoding='utf8')
