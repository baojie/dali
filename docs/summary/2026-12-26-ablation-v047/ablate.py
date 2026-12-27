"""Run every ablation variant over the ORE tasks and DL'98; one TSV row per run."""
import hashlib, json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, 'scripts')
import dl98

VARIANTS = ['base', 'base2', 'base3', 'absorb', 'define', 'index', 'tables', 'apart', 'scan', 'incview',
            'sleep', 'backjump', 'learn', 'hot', 'early', 'unit', 'sideorder', 'anywhere', 'truein',
            'indexed', 'relevant', 'labelset', 'intern', 'refine', 'seen', 'told', 'merge', 'traversal', 'split']
LIMIT = 300

def run(job):
    v, load, name = job
    env = dict(os.environ, DALI_OFF='' if v.startswith('base') else v)
    stats = Path(f'res/{v}.{load}.{name}.time')
    cmd = ['systemd-run', '--user', '--scope', '-q', '--slice=dali.slice', '-p', 'MemoryMax=6G', '-p', 'MemorySwapMax=0',
           '/usr/bin/time', '-o', str(stats), '-f', '%U %S %M', 'timeout', str(LIMIT)]
    if load == 'ore':
        cmd += ['.lake/build/bin/daliowl']
        stdin = open(f'tasks/{name}.json')
    else:
        cmd += ['.lake/build/bin/dalibench', 'data/dl98/tbox', '-v', name]
        stdin = subprocess.DEVNULL
    p = subprocess.run(cmd, env=env, stdin=stdin, capture_output=True, text=True)
    Path(f'res/{v}.{load}.{name}.out').write_text(p.stdout)
    f = stats.read_text().split('\n') if stats.exists() else []
    f = [x for x in f if x and x[0].isdigit()]
    user, system, rss = f[-1].split() if f else ('0', '0', '0')
    digest = ''
    if p.returncode == 124:
        status = 'timeout'
    elif p.returncode != 0:
        status = f'exit{p.returncode}'
    elif load == 'ore':
        lines = sorted(p.stdout.splitlines())
        status = 'partial' if any(l.startswith('unknown') for l in lines) else 'ok'
        digest = hashlib.sha1('\n'.join(lines).encode()).hexdigest()[:10]
    else:
        try:
            status = dl98.classify(name, p.stdout)
            status = 'ok' if status in ('exact', 'erratum') else status
        except Exception as e:
            status = 'invalid'
    row = f'{v}\t{load}\t{name}\t{status}\t{float(user) + float(system):.2f}\t{int(rss) // 1024}\t{digest}'
    print(row, flush=True)
    return row

if __name__ == '__main__':
    Path('res').mkdir(exist_ok=True)
    jobs = [(v, 'ore', p.stem) for v in VARIANTS for p in sorted(Path('tasks').glob('*.json'))]
    jobs += [(v, 'dl98', p.stem) for v in VARIANTS for p in sorted(Path('data/dl98/tbox').glob('*.tree'))]
    with ThreadPoolExecutor(int(sys.argv[1])) as pool:
        rows = list(pool.map(run, jobs))
    Path('results.tsv').write_text('\n'.join(rows) + '\n')
