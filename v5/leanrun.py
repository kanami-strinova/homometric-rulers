"""Run Lean with a built mathlib v4.19.0. Allows a supplementary olean path."""
from pathlib import Path
import os, sys, subprocess
base=Path(__file__).resolve().parent
local=base.parent.parent/'AttentionCases'/'.local'
lean=os.environ.get('LEAN_EXE',str(local/'lean-4.19.0-windows/bin/lean.exe') if local.exists() else 'lean')
lib=Path(os.environ.get('MATHLIB4',local/'mathlib4-4.19.0')).resolve()
supplement=base.parent.parent/'HomometricAudit'/'.deps/.lake/build/lib/lean'
def context(cwd):
    paths=[cwd]
    if supplement.exists() and 'MATHLIB4' not in os.environ:paths.append(supplement)
    paths.extend([lib/'.lake/build/lib/lean',*sorted((lib/'.lake/packages').glob('*/.lake/build/lib/lean'))])
    return dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
if __name__=='__main__':
    cwd=base/'proofs'
    sys.exit(subprocess.call([lean,'-j2',*sys.argv[1:]],cwd=cwd,env=context(cwd)))
