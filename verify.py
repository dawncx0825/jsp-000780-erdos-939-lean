"""Recheck the proof from Lean source. Run with lake env python3 verify.py."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--smoke', action='store_true', help='small sample only')
parser.add_argument('--resume', metavar='NAME', help='reuse only your own interrupted run in replay/NAME')
args = parser.parse_args()
os.chdir(Path(__file__).resolve().parent)
if sys.platform not in ('linux', 'darwin') or 'LEAN_PATH' not in os.environ:
    raise SystemExit('Use lake env python3 verify.py on Linux or macOS.')
version = subprocess.check_output(['lean', '--version'], text=True).strip()
print(version, flush=True)
if 'version 4.34.1,' not in version:
    raise SystemExit('Expected Lean 4.34.1')
packages = json.loads(Path('lake-manifest.json').read_text())['packages']
for pkg in packages:
    path = Path('.lake/packages', pkg['name'])
    rev = subprocess.check_output(['git', '-C', path, 'rev-parse', 'HEAD'], text=True)
    if rev.strip() != pkg['rev']:
        raise SystemExit('Unexpected dependency revision in ' + str(path))

if args.resume and not re.fullmatch(r'[A-Za-z0-9_-]+', args.resume):
    raise SystemExit('Give only the run name under replay/.')
name = args.resume or time.strftime('%Y%m%d-%H%M%S') + '-' + str(os.getpid())
out = Path('replay', name).resolve()
if not args.resume:
    out.mkdir(parents=True)
elif not out.is_dir():
    raise SystemExit('Unknown replay directory')
# The default is a new directory. Do not import any project objects from a Lake build.
libs = [p for p in os.environ['LEAN_PATH'].split(os.pathsep)
        if p and Path(p).resolve() != Path('.lake/build/lib/lean').resolve()]
os.environ['LEAN_PATH'] = os.pathsep.join([str(out), *libs])
os.environ['LEAN_NUM_THREADS'] = '1'
graph = json.loads(Path('sources.json').read_text())
upstream = json.loads(Path('closure.json').read_text())
print('Replay directory', out, flush=True)
started = time.monotonic()

def sha(data):
    return hashlib.sha256(data).hexdigest()

def usage():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime, r.ru_maxrss / (1048576 if sys.platform == 'darwin' else 1024)

def parse_axioms(label, data):
    if b'sorryAx' in data or b"declaration uses 'sorry'" in data:
        raise RuntimeError('Incomplete proof in ' + label)
    expected = {
        'Statement780': ['Erdos939.' + s for s in ('erdos_939', 'noFourFullTriple',
            'existenceClassification', 'noPrimitivePair', 'abundantSums', 'not_all_finite780')],
        'Original': ['Original939.main_negative', 'Original939.no_sum']
    }.get(label, [])
    for target in expected:
        match = re.search("'" + re.escape(target) + r"' depends on axioms:\s*\[([^\]]*)\]",
                          data.decode(errors='replace'))
        if not match:
            raise RuntimeError('Missing axiom report for ' + target)
        found = {s.strip() for s in match[1].split(',') if s.strip()}
        extra = found - {'propext', 'Classical.choice', 'Quot.sound'}
        if extra:
            raise RuntimeError('Unexpected axioms for ' + target + ' ' + str(extra))
        print(match[0], flush=True)

done = {}
base = sha((version + repr(packages)).encode() + Path(__file__).read_bytes())
def build(mod):
    if mod in done:
        return
    digest, deps = graph[mod]
    for d in deps:
        build(d)
    rel = mod.replace('.', '/')
    src = Path(rel + '.lean')
    obj = out / (rel + '.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    data = src.read_bytes()
    if sha(data) != digest:
        raise RuntimeError('Unexpected source ' + mod)
    if mod in upstream:
        if hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest() != upstream[mod][0]:
            raise RuntimeError('Git blob mismatch for ' + mod)
    key = sha((base + mod + digest + ''.join(done[d] for d in deps)).encode())
    log = out / (mod + '.log')
    mark = out / (mod + '.json')
    files = [obj, Path(str(obj) + '.server'), Path(str(obj) + '.private'), obj.with_suffix('.ir'), log]
    def checkpoint():
        return [key, {p.name: sha(p.read_bytes()) for p in files if p.is_file()}]
    if args.resume and mark.is_file() and obj.is_file() and log.is_file() and json.loads(mark.read_text()) == checkpoint():
        parse_axioms(mod, log.read_bytes())
        done[mod] = key
        return
    if mark.exists():
        mark.unlink()
    cmd = ['lean', '-j1', '-s131072']
    if mod in upstream:
        cmd.append('-DautoImplicit=false')
    tick = time.monotonic()
    before, _ = usage()
    result = subprocess.run(cmd + ['-o', str(obj), str(src)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    cpu, rss = usage()
    log.write_bytes(result.stdout)
    print(f'{mod}  wall={time.monotonic()-tick:.2f}s  CPU={cpu-before:.2f}s  '
          f'peak-child-to-date={rss:.1f}MiB', flush=True)
    if result.returncode:
        print(result.stdout.decode(errors='replace')[-4000:], flush=True)
        result.check_returncode()
    parse_axioms(mod, result.stdout)
    mark.write_text(json.dumps(checkpoint()))
    done[mod] = key

if args.smoke:
    build('Pieces')
    build('Job0R9T2U2Part000')
    print('Sample only. No full theorem checked.')
else:
    build('Original')
    if set(graph) != set(done) or not set(upstream) <= set(done):
        raise RuntimeError('Incomplete dependency graph')
    print('All eight axiom reports passed.')
cpu, rss = usage()
print(f'{len(done)} modules including reused checkpoints, {time.monotonic()-started:.1f}s elapsed, '
      f'{cpu:.1f}s child CPU, {rss:.1f}MiB peak individual child RSS for this invocation')
