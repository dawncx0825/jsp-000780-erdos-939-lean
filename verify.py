"""Sequential source replay for Linux/macOS. Run via lake env python3 verify.py."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--smoke', action='store_true', help='small test only, no full theorem')
args = parser.parse_args()
if sys.platform not in ['linux', 'darwin']:
    raise SystemExit('Use Linux or macOS for this replay.')
os.chdir(Path(__file__).resolve().parent)
if 'LEAN_PATH' not in os.environ:
    raise SystemExit('Run with lake env python3 verify.py')
version = subprocess.check_output(['lean', '--version'], text=True).strip()
print(version)
if 'version 4.34.1,' not in version:
    raise SystemExit('Expected Lean 4.34.1')
for pkg in json.loads(Path('lake-manifest.json').read_text())['packages']:
    path = Path('.lake/packages', pkg['name'])
    rev = subprocess.check_output(['git', '-C', path, 'rev-parse', 'HEAD'], text=True)
    if rev.strip() != pkg['rev']:
        raise SystemExit('Unexpected dependency revision in ' + str(path))

# Never use an existing local proof object. Mathlib and its dependencies may be cached.
out = Path('replay', time.strftime('%Y%m%d-%H%M%S') + '-' + str(os.getpid())).resolve()
out.mkdir(parents=True)
libs = [p for p in os.environ['LEAN_PATH'].split(os.pathsep)
        if p and Path(p).resolve() != Path('.lake/build/lib/lean').resolve()]
os.environ['LEAN_PATH'] = os.pathsep.join([str(out), *libs])
os.environ['LEAN_NUM_THREADS'] = '1'
dylib = out / ('Fast780.dylib' if sys.platform == 'darwin' else 'Fast780.so')
started = time.monotonic()
print('Fresh output directory', out, flush=True)

def usage():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime, r.ru_maxrss / (1048576 if sys.platform == 'darwin' else 1024)

def run(label, cmd):
    tick = time.monotonic()
    before, _ = usage()
    result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    cpu, rss = usage()
    (out / (label + '.log')).write_bytes(result.stdout)
    print(f'{label}  wall={time.monotonic()-tick:.2f}s  CPU={cpu-before:.2f}s  '
          f'peak-child-to-date={rss:.1f}MiB', flush=True)
    if result.returncode or b'depends on axioms' in result.stdout:
        print(result.stdout.decode(errors='replace'), flush=True)
    result.check_returncode()
    if b'sorryAx' in result.stdout or b"declaration uses 'sorry'" in result.stdout:
        raise RuntimeError('A sorry dependency was detected in ' + label)

graph = json.loads(Path('closure.json').read_text())
done = set()
def build(mod):
    if mod in done:
        return
    rel = mod.replace('.', '/')
    src = Path(rel + '.lean')
    obj = out / (rel + '.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    cmd = ['lean', '-j1', '-s65536']
    if mod in graph:
        sha, deps = graph[mod]
        data = src.read_bytes()
        if hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest() != sha:
            raise RuntimeError('Unexpected source ' + mod)
        for dep in deps:
            if dep in graph:
                build(dep)
        cmd += ['-DautoImplicit=false']
    if mod == 'Fast780':
        cmd += ['-c', str(out / 'Fast780.c')]
    if mod in ['Finite74', 'Smoke']:
        cmd += ['--load-dynlib=' + str(dylib)]
    run(mod, cmd + ['-o', str(obj), str(src)])
    if mod == 'Fast780':
        run('leanc', ['leanc', '-DLEAN_EXPORTING', '-O3', '-shared', '-o',
                      str(dylib), str(out / 'Fast780.c')])
    done.add(mod)

for mod in ['Fast780', 'Erdos939PowerfulSums.Defs', 'Generate780', 'Sound780']:
    build(mod)
if args.smoke:
    build('Smoke')
    print('Smoke test only. No claim about the full theorem.')
else:
    for mod in ['Erdos939PowerfulSums.Powerful', 'Erdos939PowerfulSums.Binomial',
                'Reduction', 'Classification780', 'Height780', 'Bridge780', 'Finite74',
                'Conditional780', 'Statement780', 'Original']:
        build(mod)
    if not set(graph) <= done:
        raise RuntimeError('Incomplete height dependency graph')
    print('Replayed the full statement with compiler trust for the finite check.')
cpu, rss = usage()
print(f'{len(done)} modules, {time.monotonic()-started:.1f}s elapsed, '
      f'{cpu:.1f}s child CPU, {rss:.1f}MiB peak individual child RSS')
