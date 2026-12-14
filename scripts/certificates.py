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

names = list(declarations())
assert len(names) == len(set(names))
if len(sys.argv) == 1:
    print('import JSP773.DLinksClosed')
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
