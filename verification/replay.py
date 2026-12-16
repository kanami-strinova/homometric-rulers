"""Rebuild in a fresh private directory from only the .lean source files.
Dependencies: Lean 4.19.0, mathlib v4.19.0 (built), Python >= 3.10, NumPy.
Use --lean and --mathlib to specify alternative installation locations.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = 'Geometry Pairing Coefficients Upper Energy Gap Transfer BlockCross Refined'.split()
REQUIRED = set('coverage expand linear_bounds sharpened weighted penalty riskGap splitErr avoid unique cover crossPacking risk_eq refined'.split())
STANDARD = {'propext', 'Quot.sound', 'Classical.choice'}
parser = argparse.ArgumentParser()
parser.add_argument('--lean',default=os.environ.get('LEAN_EXE') or 'lean')
parser.add_argument('--mathlib',type=Path,default=Path(os.environ.get('MATHLIB4') or 'mathlib'))
parser.add_argument('--extra-lib',type=Path,help='Optional additional compiled Lean library directory')
parser.add_argument('--only',choices=('proofs','tests','all'),default='all')
args=parser.parse_args()

def run(command,cwd,env=None):
    p=subprocess.run(command,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
    if p.stdout.strip(): print(p.stdout.rstrip(),flush=True)
    p.check_returncode()
    return p.stdout

def rebuild():
    lib=args.mathlib.resolve()
    out=lib/'.lake/build/lib/lean'
    paths = [args.extra_lib.resolve()] if args.extra_lib else []
    paths+=[out]+sorted((lib/'.lake/packages').glob('*/.lake/build/lib/lean'))
    if not any((p/'Mathlib/Data/Real/Basic.olean').exists() for p in paths):
        raise FileNotFoundError('Set --mathlib to a built checkout of mathlib4 v4.19.0')
    audit=set()
    with tempfile.TemporaryDirectory(prefix='audit-',dir=ROOT) as tmp:
        cwd=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[cwd,*paths])))
        vers=run([args.lean,'--version'],cwd,env)
        if '4.19.0' not in vers: raise RuntimeError('Use Lean 4.19.0')
        for module in MODULES:
            file=module+'.lean'
            src=ROOT/file
            if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',src.read_text(encoding='utf-8')):
                raise RuntimeError('Unexpected proof escape or extra assumption in '+file)
            shutil.copyfile(src,cwd/file)
            print('BUILD',file,hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)
            s=run([args.lean,file,'-o',module+'.olean'],cwd,env)
            if 'sorryAx' in s or 'warning:' in s:raise RuntimeError(s)
            for theorem,deps in re.findall(r"'(?:Ruler|LiftGrid)\.(\w+)' depends on axioms: \[(.*?)\]",s):
                unexpected=set(deps.split(', '))-STANDARD
                if unexpected:raise RuntimeError((theorem,unexpected))
                audit.add(theorem)
        if REQUIRED-audit: raise RuntimeError('Missing checks: '+str(REQUIRED-audit))
    print('PASS',len(MODULES),'Lean modules,',len(audit),'audited theorems',flush=True)

def experiments():
    import numpy as np
    print('Runtime',sys.version,'NumPy',np.__version__)
    for file in ('stress.py','geometry_check.py'):
        print('CHECK',file,hashlib.sha256((ROOT/file).read_bytes()).hexdigest(),flush=True)
        run([sys.executable,'-B',file],ROOT,dict(os.environ,PYTHONOPTIMIZE='0'))
    print('PASS independent finite checks',flush=True)

if __name__=='__main__':
    if args.only!='tests':rebuild()
    if args.only!='proofs':experiments()

