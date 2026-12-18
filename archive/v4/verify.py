"""Compare the four finite calculations with their reference logs."""
from pathlib import Path
import hashlib
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Please enable Python assertions.')
    for line in (ROOT / 'SHA256SUMS.txt').read_text(encoding='utf8').splitlines():
        digest, name = line.split('  ')
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Checksum changed for {name}')
    for test in ('green', 'rare', 'phase', 'place'):
        script = 'check_' + test + '.py'
        print('Running', script, flush=True)
        out = subprocess.check_output([sys.executable, '-B', '-X', 'utf8', script],
                                      cwd=ROOT, text=True, encoding='utf-8')
        expected = (ROOT / (test + '.log')).read_text(encoding='utf-8-sig')
        if out.strip() != expected.strip():
            raise ValueError('Unexpected output from '+script+'\n'+out)
    print('Checksums and all four records match.')
