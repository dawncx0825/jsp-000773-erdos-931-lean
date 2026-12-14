"""Recompute the finite ranges from the slope window before consulting the witness list."""
from math import gcd
from pathlib import Path
import csv, re

def data(name):
    with Path('audit',name+'.csv').open() as f:
        return {tuple(int(row[key]) for key in 'klqp' if key in row):row['route'] for row in csv.DictReader(f)}
cells=data('cells')
intervals={tuple(map(int,r)) for r in re.findall(r'^structure Links_(\d+)_(\d+) :', Path('JSP773/DTwoLinks.lean').read_text(), re.M)}
ks=dict(enumerate([197,128,89,84,80,85,87],3))
tails=dict(enumerate([92,97,102,108,113,119,124,131,136,142,148,154,160,166,171,178,183,189,195,201,207],10))
assert len(intervals)==410
assert set(cells)=={(k,l) for l in range(3,108) for k in range(l+1,ks.get(l,234)) if (k,l) not in intervals and 2*(l-24)*(k-1)<l*(12+3*l)}
local={tuple(map(int,r)) for r in re.findall(r'^namespace JSP773.R43.S(\d+)_(\d+)_(\d+)_(\d+)$',Path('JSP773/RankLocal.lean').read_text(),re.M)}
total=0
eq=set()
left=set()
for k,l in cells:
    B=l-1
    d=(B//2-1)*k-3*B+B%2
    assert d>=6
    j=1+d//(3*B)
    cutoff=max(1,1+(12*B*j-2*d)//(3*j*(j+1)))
    for q in range(1,2*B):
        h,t=divmod(2*B,q)
        fee=3*(q*h*(h-1)//2+h*t)
        assert (d>fee)==(q>=cutoff)
        for p in range(max(q+1,((k-1)*q+l-1)//l),(k*q-1)//B+1):
            if gcd(q,p)!=1 or (2*p-3)*l>=48*p+12*q: continue
            total+=1
            if d<=fee: left.add((k,l,q,p))
            if d==fee: eq.add((k,l,q,p))
assert (total,len(left),len(eq))==(566535,6498,77)
print('Admissible slopes',total,'strict cubic successes',total-len(left),'remaining',len(left),'equalities',len(eq))
assert eq==set(data('equality'))
tail={r for r in left if r[0]>=tails.get(r[1],234)}
rem=set(data('pending'))
assert (len(tail),len(local),len(rem))==(991,32,5475)
assert left==tail|local|rem and len(left)==len(tail)+len(local)+len(rem)
print('Partition after the strict test',len(tail),'tails',len(local),'local ranks',len(rem),'explicit witnesses')
