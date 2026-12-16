"""Rebuild local modules with no cached local oleans. Python 3.9+."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib, re, subprocess, tempfile
from leanrun import context, base, lean

waves = [('Scale', 'Rectangle', 'Mask'),
         ('Envelope', 'PlacementV4', 'Filler', 'LowMask'),
         ('Dual', 'Digits','BudgetMask'),
         ('Uniform',), ('Equal','Covariance'), ('Bridge','High','DirectPair'),
         ('LowerModel',), ('Isolated','Positive','Margins','Invert'),
         ('RowBound','Minimizer','ShortSector','GaussianScore'), ('Filters','Aggregation','Fisher'),
         ('FilterLink','DigitLink'), ('Reduction','Lift'), ('Assembly',),
         ('Middle','OptimalRatio'), ('Clean',), ('Sectors',), ('FullRange','Blueprint'),
         ('TransferInfo','Tracks','PlanProof','TileCore'),
         ('TilePart','AuxProof','Combine','Bad'),
         ('TileProof','RawGrid'), ('EndToEnd',), ('Progression',)]
modules = tuple(m for stage in waves for m in stage)
expected = {'Lower.Layout.cubic', 'Lower.Assembly.layout', 'Lower.Main.rare_data',
            'Lower.Main.nonrare', 'Lower.optimal_exists', 'Lower.isolated_exact',
            'Lower.optimal_pos', 'Lower.finite_ratio', 'Lower.full_range',
            'Lower.Sectors.toAssembly', 'Clean.select', 'Lift.paired_runs',
            'Margins.longSector', 'Margins.shortSector', "Filters.rare_bound'",
            'Rectangle.rectangle_bound', 'Joint.Runs.finite_ma',
            'Mask.construction_scale', 'Filler.filler_exists',
            'LowMask.addendum_mask', 'PlacementV4.cleanSelected',
            'PlacementV4.uniformN', 'BudgetMask.uniform_choice',
            'Joint.Runs.variance2_eq_maVariance', 'Joint.Runs.homometric_ma',
            'Pack.plan_exists','Pack.aux_exists','Pack.tile_exists','Pack.cover_bad',
            'Pack.raw','Pack.make','Pack.build','Lower.information','Lower.information_sign',
            'Lower.fisher_transfer','Lower.joint_lower','Lower.three_fifths',
            'Lower.Assembly.progression','Lower.isolated_information','Lower.arithmetic_design'}
std = {'propext', 'Classical.choice', 'Quot.sound'}

def check():
    all_sources = {p.stem for p in (base/'proofs').glob('*.lean')}
    if set(modules) != all_sources or len(set(modules)) != len(modules):
        raise ValueError('Check module list: '+str(all_sources.symmetric_difference(modules)))
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if 'version 4.19.0,' not in version:
        raise RuntimeError(version)
    report = [version, 'Clean rebuild, -j2 -DwarningAsError=true', '']
    with tempfile.TemporaryDirectory(prefix='ma-recheck-') as dirname:
        work = Path(dirname)
        def load_source(name):
            data = (base/'proofs'/(name+'.lean')).read_bytes()
            if re.search(rb'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', data):
                raise ValueError('Review nonstandard source token in '+name)
            (work/(name+'.lean')).write_bytes(data)
            report.append(hashlib.sha256(data).hexdigest()+'  '+name+'.lean')
        def build(name):
            result = subprocess.run([lean, '-j2', '-DwarningAsError=true', name+'.lean',
                                     '-o', name+'.olean'], cwd=work, env=context(work),
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    encoding='utf-8')
            out = result.stdout.replace('\r','')
            if result.returncode != 0:
                raise RuntimeError(out)
            lines = re.findall(r"'([^\n]+?)' depends on axioms: \[([^\]]*)\]",out,re.S)
            lines += [(s,'') for s in re.findall(r"'([^\n]+?)' does not depend on any axioms",out)]
            count = (work/(name+'.lean')).read_text(encoding='utf-8').count('#print axioms')
            if len(lines) != count:
                raise RuntimeError(name+' missing axiom report\n'+out)
            for theorem, deps in lines:
                extra = set(re.findall(r'[^,\s]+',deps)) - std
                if extra:
                    raise ValueError((theorem,extra))
            print('PASS',name,len(lines),flush=True)
            return out, [t for t,_ in lines]
        names = []
        with ThreadPoolExecutor(max_workers=4) as pool:
            for wave in waves:
                for source in wave:
                    load_source(source)
                for name, (out, checks) in zip(wave, pool.map(build, wave)):
                    report.extend(['','PASS '+name+'.lean',out.strip()])
                    names.extend(checks)
        for name in modules:
            assert (work/(name+'.lean')).read_bytes() == (base/'proofs'/(name+'.lean')).read_bytes()
        if expected-set(names):
            raise ValueError('Missing key declarations '+str(expected-set(names)))
        summary = f'PASS {len(modules)} modules, {len(set(names))} distinct declarations audited. Axiom allowlist: propext, Classical.choice, Quot.sound.'
        report.extend(['',summary])
        print(summary)
        (base/'verification.txt').write_bytes(('\n'.join(report)+'\n').encode('utf-8'))

if __name__ == '__main__':
    check()


