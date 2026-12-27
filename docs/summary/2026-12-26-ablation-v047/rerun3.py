"""Rerun the three checker switches with their own baselines, then print their table rows."""
import sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, 'scripts')
sys.path.insert(0, str(Path(__file__).parent))
import ablate
ablate.VARIANTS = ['base', 'base2', 'base3', 'indexed', 'relevant', 'labelset']
jobs = [(v, 'ore', p.stem) for v in ablate.VARIANTS for p in sorted(Path('tasks').glob('*.json'))]
jobs += [(v, 'dl98', p.stem) for v in ablate.VARIANTS for p in sorted(Path('data/dl98/tbox').glob('*.tree'))]
Path('res').mkdir(exist_ok=True); Path('res2').mkdir(exist_ok=True)
with ThreadPoolExecutor(3) as pool:
    Path('results.tsv').write_text('\n'.join(pool.map(ablate.run, jobs)) + '\n')
src = (Path(__file__).parent/'ablate2.py').read_text()
src = src.replace("for v in ablate.VARIANTS if not v.startswith('base') and v != 'refine' or v == 'base']",
                  "for v in ['base', 'indexed', 'relevant', 'labelset']]")
a, b = src.index('SAT = '), src.index('def suite(')
src = src[:a] + "SAT = ['base', 'indexed', 'relevant', 'labelset']\n\n" + src[b:]
exec(compile(src, 'ablate2', 'exec'), {'__name__': 'ablate2'})
t = (Path(__file__).parent/'table.py').read_text()
t = t.replace("out = [f'none (all on)", "rows = [r for r in rows if r[0] in ('indexed', 'relevant', 'labelset')]\nout = [f'none (all on)")
exec(compile(t, 'table', 'exec'), {'__name__': 'table'})
