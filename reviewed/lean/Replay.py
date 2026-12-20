"""Run 'python -X utf8 Replay.py' in a copy. Requires Python 3.10+, Lean 4.19.0
and built mathlib v4.19.0. No remote services or downloads. --inventory
validates hashes and reports only, without invoking the prover."""
import re, sys, hashlib
from pathlib import Path
from checker import build,ROOT,sources
GROUPS = 'MA Geometry AllMean Regular Sumsets Elimination Measured Alternation TwoPoint Bias Ruler'.split()
def inventory():
    files=ROOT/'SHA256SUMS.txt'
    for row in files.read_text(encoding='utf8').splitlines():
        sha,name=row.split('  ',1)
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=sha:
            raise ValueError('hash mismatch: '+name)
    print('SHA-256 manifest matches.')
def report(g,folder):
    log=(folder/(g+'.txt')).read_text(encoding='utf8')
    check=re.search(r'^CHECKED (\d+) source modules, (\d+) theorem declarations',log,re.M)
    ok=re.search(r'^PASS (\w+) (\d+) modules, (\d+) distinct explicit checks',log,re.M)
    if not (check and ok and ok[1]==g and ok[2]==check[1]): raise ValueError('missing result '+g)
    modules=dict((file,dig) for dig,file in re.findall(r'^([a-f0-9]{64})  (\w+\.lean)$',log,re.M))
    disk={n+'.lean':hashlib.sha256(b).hexdigest() for n,b in sources(g).items()}
    if modules!=disk or len(disk)!=int(ok[2]): raise ValueError('incomplete or stale proof log '+g)
    printed=set(re.findall(r"^'(.+)' (?:depends on axioms|does not depend on any axioms)",log,re.M))
    if len(printed)!=int(ok[3]):raise ValueError('missing checks '+g)
    return int(ok[2]), int(ok[3]), int(check[2])
if __name__=='__main__':
    inventory()
    for group in GROUPS: print(group, report(group,ROOT/'logs'))
    if sys.argv[1:]==['--inventory']:sys.exit()
    wanted=sys.argv[1:] or GROUPS
    if not set(wanted)<=set(GROUPS+['Linear','FinitePriors']):raise SystemExit('Choose from '+', '.join(GROUPS))
    (ROOT/'replay').mkdir(exist_ok=True)
    (ROOT/'.cache').mkdir(exist_ok=True)
    for group in wanted:
        build(group)
        if report(group,ROOT/'replay')!=report(group,ROOT/'logs'):
            raise ValueError('different declaration counts '+group)
    print('Lean rebuild passed for',', '.join(wanted))
