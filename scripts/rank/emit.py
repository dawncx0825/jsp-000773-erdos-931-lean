"""Reconstruct and check the remaining Appendix D rank certificates from the committed index."""
from pathlib import Path
import hashlib,re,json,sys,subprocess,tempfile
here=Path(__file__).resolve().parent
src=here.parents[1]/'JSP773'
tables=(src/'DFiniteDispatch.lean').read_text()+'\n'+(src/'RankLocal.lean').read_text()
rows={}
for l,typ in re.findall(r'^  row_(\d+) : (\w+Row\d+)$',tables.split('structure PendingRanks : Prop where')[1].split('\n\n')[0],re.M):
    rows[int(l)]=(typ,re.findall(r'^  (at_\d+_\d+_\d+) : Ranked (\d+) (\d+) (\d+) (\d+)$',tables.split('structure '+typ+' : Prop where')[1].split('\nstructure')[0].split('\n\n')[0],re.M))
    assert rows[int(l)][1],typ
assert set(rows)==set(range(26,108)),len(rows)
def name(k,l,p,q):return f'S{k}_{l}_{q}_{p}'
keys={name(*v) for _,fields in rows.values() for _,*v in fields}
assert len({(k,l) for _,fields in rows.values() for _,k,l,p,q in fields})==645
print(len(keys),'certificates for 645 cells in',len(rows),'rows')
hashes=json.loads((here/'index.json').read_text())
assert set(hashes)==keys
mixed='--mixed' in sys.argv
if mixed:
    sys.argv.remove('--mixed')
    hashes=json.loads((here/'mixed.json').read_text())
    keys=set(hashes)
    assert len(keys)==1751
    rows={0:('mixed',[('',k,l,p,q) for k,l,q,p in (n[1:].split('_') for n in sorted(keys))])}
with tempfile.TemporaryDirectory() as tmp:
    pool=Path(tmp)
    if len(sys.argv)==1:
        slopes=[list(map(int,n[1:].split('_'))) for n in sorted(keys)]
        (pool/'slopes.json').write_text(json.dumps(slopes))
        subprocess.run([sys.executable,str(here/'genall.py'),'--list',str(pool/'slopes.json'),'--out',tmp,'--jobs','3'],check=True)
    else:pool=Path(sys.argv[1])
    dest=src/'Cert'
    head=['import JSP773.DV7']
    proofs=[]
    for l,(typ,fields) in rows.items():
        proofs.append(f'private theorem rankRow{l} : {typ} where')
        for fld,k,ell,p,q in fields:
            assert mixed or int(ell)==l
            n=name(k,ell,p,q)
            path=pool/f'DRank43{n}.lean'
            blob=path.read_bytes()
            assert hashlib.sha256(blob).hexdigest()==hashes[n],n
            assert b'maxHeartbeats' not in blob and b'theorem witness :' in blob
            (dest/path.name).write_bytes(blob)
            head.append('import JSP773.Cert.'+path.stem)
            proofs.append(f'  {fld} := R43.{n}.witness')
        proofs.append('')
    if mixed:sys.exit()
    proofs+=['private theorem ranksClosed : PendingRanks where']+[f'  row_{l} := rankRow{l}' for l in rows]
    proofs+=['','theorem unequal_ranked (links : LinkInputs) (finite : V7Inputs)',
        '    (k ℓ : ℕ) (hl : 3 ≤ ℓ) (hk : ℓ < k) : Both k ℓ :=',
        '  unequal_v7 links finite ranksClosed k ℓ hl hk',
        '', 'theorem erdos931_ranked (eq : ∀ k : ℕ, 3 ≤ k → Both k k)',
        '    (links : LinkInputs) (finite : V7Inputs) : Erdos931Statement :=',
        '  erdos931_v7 eq links finite ranksClosed','','#check ranksClosed','#print axioms ranksClosed','#check erdos931_ranked','#print axioms erdos931_ranked','end JSP773.DFiniteSlope']
    (src/'DRanksClosed.lean').write_text('\n'.join(head+['','namespace JSP773.DFiniteSlope','']+proofs)+'\n')
