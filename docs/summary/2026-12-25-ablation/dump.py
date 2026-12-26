import json, sys
from pathlib import Path
sys.path.insert(0, 'scripts')
import ore
files = Path(sys.argv[1])  # pool_sample/files of the ORE 2015 corpus
out = Path('tasks'); out.mkdir(exist_ok=True)
for track, ids in (('el', '9612 1493 4655 3313 13578 8864 2129 15793'), ('dl', '15944 8744 6817 6999 9772 13762')):
    for i in ids.split():
        (out / f'{track}_{i}.json').write_text(json.dumps(ore.task(files / f'ore_ont_{i}.owl')))
        print(track, i, flush=True)
