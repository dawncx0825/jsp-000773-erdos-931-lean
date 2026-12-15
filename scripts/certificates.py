"""Print and verify the auxiliary certificate signatures, including pure kernel computations."""
from collections import Counter
from pathlib import Path
import json, re, sys

root = Path(__file__).resolve().parents[1]
cert = root / 'JSP773' / 'Cert'
def declarations():
    for index in ['index.json', 'mixed.json']:
        for name in sorted(json.loads((root/'scripts/rank'/index).read_text())):
            yield f'JSP773.R43.{name}.witness'
    for i in range(1623):
        yield f'JSP773.Interval.R{i}.checked'
    yield 'cert1623'
    for i in range(144):
        if i == 26:
            yield 'JSP773.Cert.TriHTest.marks'
        elif i == 121:
            yield 'JSP773.Cert.TriH121.marks'
        else:
            yield f'JSP773.Cert.TriH{i:03}.marksG_{i:03}'
        module = f'TriDI{i:03}'
        body = (cert/(module+'.lean')).read_text()
        for name in re.findall(r'^theorem (\w+) ', body, re.M):
            yield f'JSP773.Cert.{module}.{name}'

    for k in (4, 5, 6):
        yield f'JSP773.EqB.tbl{k}_cert'
    for i in range(4):
        for j in range(4):
            for t in 'abcd':
                yield f'JSP773.EqB.blk_{i}_{j}_{t}'
    for n in range(6):
        yield f'JSP773.TriC0.lowGroup{n}_eq'
        for k in (1, 2, 5, 13, 16, 22, 31):
            yield f'JSP773.TriC0.lowCheck{k}_{n}'
    files = sorted([*cert.glob('TriC4Blk*.lean'), *cert.glob('TriC4TabOK*.lean')])
    items = [name for p in files for name in re.findall(r'^theorem (\w+) ', p.read_text(), re.M)]
    assert len(files) == 130 and len(items) == 455
    yield from items

names = list(declarations())
assert len(names) == len(set(names))
if len(sys.argv) == 1:
    print('import JSP773.Solution')
    for name in names:
        print(f'#check {name}\n#print axioms {name}')
else:
    log = Path(sys.argv[1]).read_text()
    got = []
    for line in log.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if not m:
            continue
        group = m[2] or ''
        if group:
            assert set(group.split(', ')) <= {'propext','Classical.choice','Quot.sound'}, line
        got.append((m[1],group))
    print('Certificate declarations', len(got), 'expected', len(names))
    print(Counter(group or 'none' for _,group in got))
    assert 'error:' not in log and [name for name,_ in got] == names
