"""Split seven low-range certificates into disjoint ranges of the packed label code.
Run from the repository root. Every filtered subtable is checked against the original in Lean.
"""
from pathlib import Path
import re
cert = Path('JSP773/Cert')
blocks = {1:50,2:51,5:64,13:203,16:217,22:370,31:523}
def all_blocks():
    return [(a,b,x,y) for a in ('false','true') for b in ('false','true')
            for x in range(1,19) for y in range(1,19-x)]
def tables():
    data = (cert/'TriC4TabLow.lean').read_text()
    ts = []
    for line in data.splitlines():
        if line.startswith('def LtabLow_'):
            ts.append([])
        elif line.startswith('  ['):
            ts[-1].append([(int(e.split(',')[1]),e) for e in re.findall('⟨([^⟩]+)⟩',line)])
    assert len(ts)==66 and sum(map(len,ts))==388
    labels=sorted(g for chunk in ts for row in chunk for g,e in row)
    cuts=[0]+[labels[i*len(labels)//6] for i in range(1,6)]+[10**14]
    print(len(labels),cuts)
    return ts,cuts
def emit():
    ts,cuts=tables()
    for n,(a,b) in enumerate(zip(cuts,cuts[1:])):
        text=f'''import JSP773.Cert.TriC4TabLow
namespace JSP773.TriC0
set_option maxRecDepth 8000000
set_option Elab.async false

'''
        for i,t in enumerate(ts):
            rows=['['+','.join('⟨'+e+'⟩' for g,e in row if a<=g<b)+']' for row in t]
            text+=f'private def t{n}_{i} : List (List Ent) := ['+',\n'.join(rows)+']\n'
            text+=f'private theorem ev{n}_{i} : LtabLow_{i}.map (filterGrp {a} {b}) = t{n}_{i} := by decide +kernel\n\n'
        text+=f'def lowGroup{n} : List (List Ent) := '+' ++ '.join(f't{n}_{i}' for i in range(len(ts)))+'\n'
        text+=f'theorem lowGroup{n}_eq : LtabLow.map (filterGrp {a} {b}) = lowGroup{n} := by\n'
        text+='  simp only [LtabLow, List.map_append, lowGroup'+str(n)+', '+', '.join(f'ev{n}_{i}' for i in range(len(ts)))+']\nend JSP773.TriC0\n'
        (cert/f'TriGroup{n}.lean').write_text(text)
        for k,i in blocks.items():
            args=' '.join(map(str,all_blocks()[i]))
            (cert/f'TriSlice{k}_{n}.lean').write_text(f'''import JSP773.Cert.TriGroup{n}
namespace JSP773.TriC0
set_option maxRecDepth 8000000
theorem lowCheck{k}_{n} : blockOKT certLow lowGroup{n} {args} = true := by
  decide +kernel
end JSP773.TriC0
''')
if __name__=='__main__':emit()
