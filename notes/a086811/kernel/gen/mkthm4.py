import sys,glob,re
# usage: mkthm4.py out.lean t d k statesfile valuesglob W F
out,t,d,k,stf,vg,W,F=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5],sys.argv[6],sys.argv[7],sys.argv[8]
def chunk(m):
    h=m.group(1)
    if len(h)<=4096: return '0x'+h
    cs=[]
    while h:
        cs.append(h[-4096:]); h=h[:-4096]
    return 'joinH ['+', '.join('0x'+c for c in cs)+']'
st={}
for l in open(stf):
    z,j,rest=l.rstrip('\n').split(' ',2); st[(z,int(j))]=re.sub(r'0x([0-9a-f]+)',chunk,rest)
vals={}
for f in glob.glob(vg):
    for l in open(f):
        z,i,S,E,ok=l.split(); z={'1':'true','-1':'false'}.get(z,z); vals[(z,int(i))]=(S,E,ok)
props=[]; defs=[]
for z in ('true','false'):
    for j in range(1<<k):
        nm=f'st{t}_{z}_{j}'
        defs.append(f'def {nm} : St := {st[(z,j)]}')
        props.append(f'stateAt 3076 {t} {W} {F} {z} (bitsOf {k} {j}) = some (levelsFrom 3076 {t} {W} {F} {z} {k}, {nm})')
        for i in range(1<<d):
            if i % (1<<k) != j: continue
            S,E,ok=vals[(z,i)]
            props.append(f'taskFrom 3076 {t} {W} {F} {z} {k} {nm} (bitsOf {d-k} {i>>k}) = ⟨{S}, {E}, {ok}⟩')
with open(out,'w') as f:
    f.write('import Cert16\nopen MolCert\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n')
    f.write('\n'.join(defs)+'\n')
    f.write('set_option profiler true\nset_option profiler.threshold 1000\n')
    f.write(f'theorem part{t} :\n  ' + ' ∧\n  '.join(f'({p})' for p in props) + ' :=\n  ⟨' + ',\n   '.join('by decide +kernel' for _ in props) + '⟩\n')
print(len(props))
