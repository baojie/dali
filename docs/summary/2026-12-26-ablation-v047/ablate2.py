"""Second round: ORE three times in shuffled order, then the W3C OWL 2 suite per variant."""
import os, random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import ablate

jobs = [(v, p.stem, r) for r in range(3) for p in sorted(Path('tasks').glob('*.json'))
        for v in ablate.VARIANTS if not v.startswith('base') and v != 'refine' or v == 'base']
random.Random(1).shuffle(jobs)

def run(j):
    v, name, r = j
    # a per-repeat label keeps the output files of the repeats apart
    row = ablate.run((v if r == 0 else f'{v}#{r}', 'ore', name)) if False else one(v, name, r)
    return row

def one(v, name, r):
    env = dict(os.environ, DALI_OFF='' if v == 'base' else v)
    stats = Path(f'res2/{v}.{r}.{name}.time')
    p = subprocess.run(['systemd-run', '--user', '--scope', '-q', '--slice=dali.slice', '-p', 'MemoryMax=6G', '-p', 'MemorySwapMax=0',
                        '/usr/bin/time', '-o', str(stats), '-f', '%U %S', 'timeout', '300', '.lake/build/bin/daliowl'],
                       env=env, stdin=open(f'tasks/{name}.json'), capture_output=True, text=True)
    f = [x for x in stats.read_text().split('\n') if x and x[0].isdigit()] if stats.exists() else []
    cpu = sum(map(float, f[-1].split())) if f else 0
    status = 'timeout' if p.returncode == 124 else 'ok' if p.returncode == 0 else f'exit{p.returncode}'
    row = f'{v}\t{r}\t{name}\t{status}\t{cpu:.2f}'
    print(row, flush=True)
    return row

SAT = ['base', 'base2'] + [v for v in ablate.VARIANTS if not v.startswith('base') and
       v not in ('refine', 'seen', 'told', 'merge', 'traversal', 'split', 'intern')]

def suite(v):
    env = dict(os.environ, DALI_OFF='' if v.startswith('base') else v)
    subprocess.run(['systemd-run', '--user', '--scope', '-q', '--slice=dali.slice', '-p', 'MemoryMax=8G', '-p', 'MemorySwapMax=0',
                    'python3', '-B', 'scripts/stage5.py', '--timeout', '15', '--jobs', '3', '--out', f'res2/owl2.{v}.tsv'],
                   env=env, stdout=open(f'res2/owl2.{v}.log', 'w'), stderr=subprocess.STDOUT)
    print('suite done', v, flush=True)

Path('res2').mkdir(exist_ok=True)
with ThreadPoolExecutor(3) as pool:
    Path('ore2.tsv').write_text('\n'.join(pool.map(run, jobs)) + '\n')
with ThreadPoolExecutor(3) as pool:
    pass
for v in SAT:
    suite(v)
