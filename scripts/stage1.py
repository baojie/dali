#!/usr/bin/env python3
"""Run each Stage 1 test in isolation; preserve raw output under data/. Standard library only.
Run under a systemd memory scope. Exit nonzero on wrong answers or harness failures.
"""
import argparse
import collections
from pathlib import Path
import subprocess
import sys
import time
import xml.etree.ElementTree as ET


def run(cmd, seconds):
    start = time.monotonic()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=seconds)
        if p.returncode:
            raise RuntimeError(f'{cmd}: exit {p.returncode}: {p.stderr}')
        return p.stdout, int((time.monotonic()-start)*1000)
    except subprocess.TimeoutExpired:
        return None, int((time.monotonic()-start)*1000)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--data', type=Path, default=Path('data/pellet'))
    ap.add_argument('--timeout', type=int, default=300)
    a = ap.parse_args()
    out = Path('data/stage1-results')
    out.mkdir(parents=True, exist_ok=True)
    total_wrong = 0
    for suite in ['krss-tests', 'dig-test']:
        counts = collections.Counter(dict.fromkeys(['pass', 'wrong', 'unknown', 'timeout', 'unsupported'], 0))
        def report(name, expected, answer, ms, cert, reason=''):
            status = answer if answer in ['unknown', 'timeout', 'unsupported'] else ('pass' if answer == expected else 'wrong')
            counts[status] += 1
            print(f'{suite}/{name}\texpected={expected}\tanswer={answer}\tms={ms}\tcertificate={cert}\t{reason}', flush=True)
        root = a.data / suite
        if not root.is_dir():
            raise RuntimeError(f'missing suite: {root}')
        if suite == 'krss-tests':
            for f in sorted(root.glob('*.tkb')):
                if not f.with_suffix('.tree').exists():
                    raise RuntimeError(f'missing expected hierarchy: {f}')
                s, ms = run(['.lake/build/bin/dalibench', str(root), '-v', f.stem], a.timeout)
                (out / (f.stem+'.txt')).write_text(s or 'timeout\n')
                if s is None:
                    report(f.stem, 'true', 'timeout', ms, 'none')
                else:
                    rows = [x.split('\t')[1:] for x in s.splitlines() if x.startswith('RESULT\t')]
                    if len(rows) != 1: raise RuntimeError('missing benchmark result')
                    name, expected, answer, elapsed, cert = rows[0]
                    report(name, expected, answer, elapsed, cert)
        else:
            for f in sorted(root.glob('*/queries.xmlf')):
                kb = f.parent / 'kb.xmlf'
                # Inventory only: Lean independently reads and interprets each query.
                raw = f.read_bytes()
                try: src = raw.decode('utf-8')
                except UnicodeDecodeError: src = raw.decode('latin-1')
                queries = list(ET.fromstring('<asks>'+src+'</asks>'))
                for q in queries:
                    ident = q.attrib['id']
                    expected = 'true' if ident.startswith('true') else 'false' if ident.startswith('false') else None
                    if expected is None: raise RuntimeError('query has no expected result')
                    s, ms = run(['.lake/build/bin/dalidig', str(kb), str(f), ident], a.timeout)
                    name = f.parent.name+'/'+ident
                    (out / (f.parent.name+'-'+ident+'.txt')).write_text(s or 'timeout\n')
                    if s is None: report(name, expected, 'timeout', ms, 'none')
                    elif s.startswith('unsupported\t'):
                        report(name, expected, 'unsupported', ms, 'none', s.strip().split('\t',1)[1])
                    else:
                        row = s.strip().split('\t')
                        if len(row) != 5 or row[0] != ident or row[1] != expected:
                            raise RuntimeError(f'invalid DIG output: {s}')
                        report(name, expected, row[2], row[3], row[4])
        print(suite+' summary: '+', '.join(f'{k}={v}' for k,v in counts.items()), flush=True)
        if sum(counts.values()) == 0: raise RuntimeError('empty suite')
        total_wrong += counts['wrong']
    return bool(total_wrong)

if __name__ == '__main__':
    sys.exit(main())
