"""Print signatures and axioms for the reduction and its individual proof inputs."""
from pathlib import Path
import re, sys
from collections import Counter
root = Path(__file__).resolve().parents[1]
def names():
    yield from re.findall(r'^#check (.+)$', (root/'Check.lean').read_text(), re.M)
    yield 'JSP773.finite_of_pair'
    yield 'JSP773.TriH.bounded_sound'
    yield 'JSP773.TriH.ordGE_JvalG_bounded'
    yield 'JSP773.DSec1.reduced_shift_X'
    yield 'JSP773.DCheck.record_no_relation_two'
    for x in 'mark one two small laurent'.split():
        yield 'JSP773.TriLink.Ready.' + x
    for i in range(144):
        for p in ['ready','one_s','two_s']:
            yield f'JSP773.TriLink.{p}{i}'
    ns='JSP773.DFiniteSlope.'
    for x in 'replayCell removeRank removeCount both_of_packed two1623'.split():
        yield ns+x
    cells=[n for p in sorted((root/'JSP773').glob('DCells*.lean')) for n in re.findall(r'^theorem (cell_\d+_\d+) ',p.read_text(),re.M)]
    assert len(set(cells))==len(cells)==2325
    for name in cells: yield ns+name
    for i in range(1623): yield ns+f'exclude{i}'
    for x in 'unequal_after_rank unequal_v7 unequal_ranked erdos931_ranked shortClosed erdos931_finite linksClosed unequal_closed erdos931_unequal erdos931_of_equal'.split():
        yield ns+x
    for name in (
        'TriC1.blockFilter_sound', 'TriC4.finish_range', 'TriC4.clearRange_of_check',
        'TriC4.marks_low', 'TriC4.marks_middle', 'TriC4.marks_high',
        'TriC7.owed_marks', 'TriC7.owed_middle_ends',
        'equalLengths_onePole_isEmpty', 'equalLengths_twoPole_isEmpty',
        'triples_onePole_isEmpty', 'triples_twoPole_isEmpty',
        'equalLengths_isEmpty', 'coreExclusion', 'erdos931_from_cases',
        'erdos931_of_halves', 'erdos_931',
    ):
        yield 'JSP773.' + name
expected=list(names())
assert len(expected)==len(set(expected))
if len(sys.argv)==1:
    print('import JSP773.Solution')
    for name in expected: print(f'#check {name}\n#print axioms {name}')
else:
    log=Path(sys.argv[1]).read_text()
    got=re.findall("^'([^']+)' depends on axioms: (.*)$",log,re.M)
    print('expected',len(expected),'observed',len(got),Counter(ax for _,ax in got))
    errors=[name for name,ax in got if ax!='[propext, Classical.choice, Quot.sound]']
    missing=set(expected)-{name for name,_ in got}
    assert not errors and not missing, (errors[:10],sorted(missing)[:10])
    assert [n for n,_ in got]==expected and 'error:' not in log
