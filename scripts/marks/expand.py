"""Regenerate the checked expansion tables for large marked-point replays.
Run at the repository root. With no arguments, regenerate all existing table modules.
Every table fragment must agree with expandAll by kernel reduction.
"""
from pathlib import Path
from collections import defaultdict
from ast import literal_eval
import re,sys
from math import comb
from itertools import groupby

def fetch(n):
 t=Path(f'JSP773/Cert/TriDI{n:03}.lean').read_text()
 k,l=map(int,re.search(r'def s'+str(n)+r' : SHead := .*?k := (\d+), l := (\d+)',Path('JSP773/DChainRecs.lean').read_text()).groups())
 w,o,s,t0,A,B=map(int,re.search(r'w := (\d+), o := (\d+), s := (\d+), t0 := (\d+), A := (\d+), B := (\d+)',t).groups())
 cap=w-min(A,s if k%2 else A)-min(B,t0 if l%2 else B)-1
 jets=[literal_eval(l.split(':=')[1].strip().replace('⟨','(').replace('⟩',')')) for l in t.splitlines() if l.startswith('def jets')]
 return k,l,w,o,cap,jets

def expand(j,w,o,cap):
 u,v,ms=j
 d=defaultdict(int)
 for f,g,p,n in ms:
  A={(0,0,u,v):p-n}
  for side,xs in enumerate([f,g]):
   for i,a in groupby(sorted(xs)):
    h=len(list(a)); B=defaultdict(int)
    for (grp,sp,y,z),c in A.items():
     for m in range(min((cap-sp)//i,h)+1):
      B[grp+m*(w+1)**(i-1+o*side),sp+i*m,y-m*(1-side),z-m*side]+=c*comb(h,m)*(-1)**((i-1)*(h-m))
    A=B
  for row,c in A.items():d[row]+=c
 return sorted((g*1024+y*32+z,g,sp,y,z,max(c,0),max(-c,0)) for (g,sp,y,z),c in d.items() if c)

def emit(n):
 idx=f'{n:03}'; base=Path('JSP773/Cert')
 k,l,w,o,_,jets=fetch(n)
 src=(base/f'TriDI{idx}.lean').read_text()
 s,t0,A,B=map(int,re.search(r's := (\d+), t0 := (\d+), A := (\d+), B := (\d+)',src).groups())
 assert jets
 caps={(i,j):max(0,w-(s if i*2+1==k else A)-(t0 if j*2+1==l else B)-1) for i in range(k) for j in range(l)}
 p=base/f'TriH{idx}.lean'
 text=f"""import JSP773.TriExpanded
import JSP773.Cert.TriDI{idx}

namespace JSP773.Cert.TriH{idx}
open JSP773.TriC0 JSP773.TriD JSP773.TriH JSP773.Cert.TriDI{idx}
set_option maxRecDepth 4000000
set_option Elab.async false

private theorem lenF : sideF.levs.length = {k} := by decide +kernel
private theorem lenG : sideG'.levs.length = {l} := by decide +kernel
theorem certWFX_{idx} : certWFX cert = true := by decide +kernel
theorem sideMarkOK_F : sideMarkOK sideF = true := by decide +kernel
theorem sideMarkOK_G : sideMarkOK sideG' = true := by decide +kernel
theorem bndOK_{idx} : bndOK cert sideF sideG' 64 = true := by decide +kernel

"""
 split=n in {9,10,11}
 consumer=text
 for r in sorted(set(caps.values()),reverse=True):
  if split:
   text=consumer.split('private theorem lenF')[0]
  tabs=[]
  groups=[]
  for a,js in enumerate(jets):
   if not split or sum(len(z[2]) for z in js)<=36:
    groups.append((f'jets{a}',js))
    continue
   start=0
   while start<len(js):
    end=start+1
    while end<len(js) and sum(len(z[2]) for z in js[start:end+1])<=32:
     end+=1
    var=f'j{r}_{a}_{start}'
    group=js[start:end]
    groups.append((var,group))
    text+=f'private def {var} : List Jet := '+str(group).replace('(','⟨').replace(')','⟩')+'\n'
    start=end
  for a,(var,js) in enumerate(groups):
   parts=[]
   for z,j in enumerate(js):
    entries=expand(j,w,o,r)
    tag=f'e{r}_{a}_{z}'
    chunks=[]
    for b in range(0,len(entries),100):
     chunks.append(tag+f'_{b}')
     text+=f'private def {chunks[-1]} : List Ent := ['+', '.join('⟨'+','.join(map(str,v))+'⟩' for v in entries[b:b+100])+']\n'
    parts.append(' ++ '.join(chunks) if chunks else '[]')
   tabs.append(f't{r}_{a}')
   text+=f'private def t{r}_{a} : List (List Ent) := ['+', '.join(parts)+']\n'
   text+=f'private theorem ev{r}_{a} : expandAll true cert.shF cert.shG {r} {var} = t{r}_{a} := by decide +kernel\n\n'
  text+=f'private def tab{r} : List (List Ent) := '+' ++ '.join(tabs)+'\n'
  text+=f'private theorem table{r} : expandAll true cert.shF cert.shG {r} cert.jets = tab{r} := by\n'
  text+=f'  change expandAll true cert.shF cert.shG {r} ('+' ++ '.join(var for var,js in groups)+f') = tab{r}\n'
  text+='  simp only [expand_append, tab'+str(r)+', '+', '.join(f'ev{r}_{a}' for a in range(len(groups)))+']\n\n'
  if split:
   text=text.replace('private def tab','def tab').replace('private theorem table','theorem table')
   (base/f'TriTab{idx}R{r}.lean').write_text(text+f'end JSP773.Cert.TriH{idx}\n')
 if split:
  text=consumer.replace('import JSP773.Cert.TriDI'+idx,'\n'.join(
   f'import JSP773.Cert.TriTab{idx}R{r}' for r in sorted(set(caps.values()))))
 names=[]
 for (i,j),r in caps.items():
  names.append(f'pair_{i}_{j}')
  text+=f"""private theorem pair_{i}_{j} : boundedIdx cert sideF sideG' {i} {j} = true :=
  bounded_of_table cert sideF sideG' {i} {j} {r} tab{r} (by decide +kernel) table{r} (by decide +kernel)

"""
 text+=f"""theorem marksG_{idx} : BoundedMarks cert sideF sideG' := by
  intro i hi j hj
  rw [lenF] at hi
  rw [lenG] at hj
  interval_cases i <;> interval_cases j
  exacts [{', '.join(names)}]

#print axioms marksG_{idx}
end JSP773.Cert.TriH{idx}
"""
 p.write_text(text)

if __name__=='__main__':
 indices=[int(a) for a in sys.argv[1:]] or [
  int(p.stem[4:]) for p in sorted(Path('JSP773/Cert').glob('TriH[0-9][0-9][0-9].lean'))
  if p.read_text().startswith('import JSP773.TriExpanded')]
 for n in indices:
  print(f'Rebuilding table {n:03}')
  emit(n)
