"""Check the generated source inventory and the exceptional rows independently of Lake."""
from pathlib import Path
import collections, csv, hashlib, json, re, subprocess, sys
root = Path(__file__).resolve().parents[1]
src = root/'JSP773'
subprocess.run([sys.executable, str(root/'scripts/counts.py')], cwd=root, check=True)
def rows(file):
    with (root/'audit'/file).open() as f:
        return list(csv.DictReader(f))
assert (root/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.34.1'
mathlib,=[p for p in json.loads((root/'lake-manifest.json').read_text())['packages'] if p['name']=='mathlib']
assert mathlib['rev']=='d13f23b723b8a846827a245b89c10fc7d3f11612'
modules=set()
for line in (root/'audit/oai.tsv').read_text().splitlines():
    module,old,expected=line.split()
    blob=(root/'oai_lean'/(module.replace('.','/')+'.lean')).read_bytes()
    assert hashlib.sha1(b'blob '+str(len(blob)).encode()+b'\0'+blob).hexdigest()==expected==old,module
    modules.add(module)
assert len(modules)==747 and modules==set((root/'scripts/openai_modules.txt').read_text().split())
print('OpenAI modules checked against pinned Git blob hashes',len(modules))
cells=rows('cells.csv')
pairs={(int(r['k']),int(r['l'])):r['route'] for r in cells}
assert len(pairs)==len(cells)==13259
print('Finite partition',collections.Counter(pairs.values()))
def key(r):
    return tuple(int(r[t]) for t in 'klqp')
def excess(k,l,q,p):
    B=l-1
    delta=(B//2-1)*k-3*B+B%2
    return delta-3*sum(range(2*B-q,0,-q))
eq=rows('equality.csv')
assert len(set(map(key,eq)))==len(eq)==77 and all(excess(*key(r))==0 for r in eq)
remaining=rows('pending.csv')
groups=collections.Counter(r['route'] for r in remaining)
assert groups=={'rank':2396,'cubic':3048,'quartic':31}
assert len(set(map(key,remaining)))==len(remaining)
assert set(key(r)[:2] for r in remaining)=={pair for pair,v in pairs.items() if v.startswith('pending_')}
assert all(excess(*key(r))<=0 for r in remaining)
print('Exceptions for kernel replay',groups,'strict boundary records before tail cut',len(eq))
R=root/'scripts/rank'
ranks={f'S{k}_{l}_{q}_{p}' for k,l,q,p in map(key,(r for r in remaining if r['route']=='rank'))}
assert ranks == {x for f in ['index.json','mixed.json'] for x in json.loads((R/f).read_text())}
cert=src/'Cert'
assert {p.stem[7:] for p in cert.glob('DRank43S*.lean')}==ranks
assert {p.stem for p in cert.glob('Interval*.lean')}=={f'Interval{i:04}' for i in range(1623)}
links=rows('tri-links.csv')+rows('tri96.csv')
assert sorted(int(r['record']) for r in links)==list(range(144))
assert all((cert/f'TriDI{i:03}.lean').exists() and ((src/f'TriMark{i:03}.lean') if i in (26,121) else (cert/f'TriH{i:03}.lean')).exists() for i in range(144))
print('Identity methods',collections.Counter(r['method'] for r in links))
bad=re.compile(rb'\b(?:native_decide|sorry|sorryAx|admitAx)\b|^\s*(?:axiom|admit|unsafe|implemented_by|run_tac)\b',re.M)
paths=sorted(src.rglob('*.lean'))
for p in paths:
    b=p.read_bytes()
    assert not bad.search(b),p
    if b'set_option maxHeartbeats' in b:
        assert p.parent==cert and p.stem.startswith(('R1623','Interval')),p
print('Lean modules',len(paths))
def check_digest(p, expected):
    assert hashlib.sha256(p.read_bytes()).hexdigest()==expected,p
for index in ['index.json','mixed.json']:
    for name,digest in json.loads((R/index).read_text()).items():
        check_digest(cert/f'DRank43{name}.lean',digest)
for inventory in ['interval.sha256','tracked.sha256']:
    verified=set()
    for line in (root/'audit'/inventory).read_text().splitlines():
        expected,path=line.split('  ',1)
        assert path not in verified
        check_digest(root/path,expected)
        verified.add(path)
    if inventory=='interval.sha256':
        assert verified=={f'JSP773/Cert/Interval{i:04}.lean' for i in range(1623)}
    print('Verified',inventory,len(verified))
