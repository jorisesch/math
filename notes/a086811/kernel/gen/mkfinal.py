import re,sys,os
# usage: mkfinal.py out.lean datadir
out,dd=sys.argv[1],sys.argv[2]
here=os.path.dirname(os.path.abspath(__file__))+'/..'
mods=['Packed','Algo','Ops','Reduction','Dfs','PG','Step','Terms','Walk','Split','Start','Run','Checks','Final','Main']
def chunk(m):
    h=m.group(1)
    if len(h)<=4096: return '0x'+h
    cs=[]
    while h: cs.append(h[-4096:]); h=h[:-4096]
    return 'joinH ['+', '.join('0x'+c for c in cs)+']'
parts=['import Mathlib\n']
for m in mods:
    src=open(f'{here}/{m}.lean').read()
    src='\n'.join(l for l in src.split('\n') if not l.startswith('import '))
    parts.append(f'section Mod{m}\n{src}\nend Mod{m}\n')
W,F=128,80
def states(f):
    st={}
    for l in open(f):
        z,j,rest=l.rstrip('\n').split(' ',2); st[(z,int(j))]=re.sub(r'0x([0-9a-f]+)',chunk,rest)
    return st
def vals(f):
    v={}
    for l in open(f):
        z,i,S,E,ok=l.split(); z={'1':'true','-1':'false'}.get(z,z); v[(z,int(i))]=(S,E,ok)
    return v
cfg={1:(3,5,states(f'{dd}/st1_k3.txt'),vals(f'{dd}/t1_d8_w128_values.txt')),
     2:(2,4,states(f'{dd}/st2_k2.txt'),vals(f'{dd}/t2_d6_w128_values.txt'))}
direct={4:{'true':('-34669152654386055429806804190981','240487987651171812'),'false':('97765349460864889892855316064574','1433862574315118')},
 769:{'true':('-302231454903657293676544','1'),'false':('906694364710971881029632','1')},
 1538:{'true':('0','0'),'false':('1208925819614629174706176','0')},
 3076:{'true':('-1208925819614629174706176','0'),'false':('1208925819614629174706176','0')}}
L=[]
L.append('section Facts\nopen Finset MolRed MolCert MolDfs MolProof\n')
props=[]; prfs=[]
sums={}
for t,(k,d,st,vs) in cfg.items():
    for z in ('true','false'):
        nm=f'st{t}{z[0].upper()}'
        for j in range(1<<k):
            L.append(f'def {nm}_{j} : St := {st[(z,j)]}')
        L.append(f'def {nm} (j : ℕ) : St := [{", ".join(f"{nm}_{j}" for j in range(1<<k))}].getD j {nm}_0')
        vn=f'v{t}{z[0].upper()}'
        n=1<<(k+d)
        L.append(f'def {vn} (i : ℕ) : Res := [{", ".join("⟨"+vs[(z,i)][0]+", "+vs[(z,i)][1]+", "+vs[(z,i)][2]+"⟩" for i in range(n))}].getD i ⟨0, 0, false⟩')
        S=sum(int(vs[(z,i)][0]) for i in range(n)); E=sum(int(vs[(z,i)][1]) for i in range(n))
        sums[(t,z)]=(str(S),str(E))
        props.append(f'AllLt (fun j => stateAt 3076 {t} {W} {F} {z} (bitsOf {k} j) = some (levelsFrom 3076 {t} {W} {F} {z} {k}, {nm} j)) (2 ^ {k})')
        prfs.append('⟨'*(1<<k)+'trivial'+''.join(', by decide +kernel⟩' for _ in range(1<<k)))
        props.append(f'AllLt (fun i => taskFrom 3076 {t} {W} {F} {z} {k} ({nm} (i % 2 ^ {k})) (bitsOf {d} (i / 2 ^ {k})) = {vn} i) (2 ^ ({k} + {d}))')
        prfs.append('⟨'*n+'trivial'+''.join(', by decide +kernel⟩' for _ in range(n)))
        props.append(f'(∑ i ∈ range (2 ^ ({k} + {d})), ({vn} i).S = Sv {t} {z} ∧ ∑ i ∈ range (2 ^ ({k} + {d})), ({vn} i).E = Ev {t} {z} ∧ ∀ i < 2 ^ ({k} + {d}), ({vn} i).ok = true)')
        prfs.append('⟨by decide +kernel, by decide +kernel, by decide +kernel⟩')
for t,dz in direct.items():
    for z in ('true','false'):
        S,E=dz[z]; sums[(t,z)]=(S,E)
        props.append(f'runAll 3076 {t} {W} {F} {z} = ⟨Sv {t} {z}, Ev {t} {z}, true⟩'); prfs.append('by decide +kernel')
ts=[1,2,4,769,1538,3076]
L.append('def Sv (t : ℕ) (z : Bool) : ℤ := match t, z with\n'+''.join(f'  | {t}, {z} => {sums[(t,z)][0]}\n' for t in ts for z in ('true','false'))+'  | _, _ => 0')
L.append('def Ev (t : ℕ) (z : Bool) : ℕ := match t, z with\n'+''.join(f'  | {t}, {z} => {sums[(t,z)][1]}\n' for t in ts for z in ('true','false'))+'  | _, _ => 0')
D={1:'(3 + 5)',2:'(2 + 4)',4:0,769:0,1538:0,3076:0}
head=['maskOf oddPrimes3076 = primesUpTo 3076','nodupM oddPrimes3076 0 = true']+[f'lvCheck 3076 {t} {W} {F} {D[t]} = true' for t in ts]
head.append('(tList.map fun t => numT t * (Sv t true + Sv t false) + |numT t| * ((Ev t true : ℤ) + Ev t false)).sum < 0')
props=head+props; prfs=['by decide +kernel']*len(head)+prfs
L.append('set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem kernelFacts :\n  '+' ∧\n  '.join(f'({p})' for p in props)+' :=\n  ⟨'+',\n   '.join(prfs)+'⟩\n')
L.append('end Facts\n')
parts.append('\n'.join(L))
open(f'{dd}/../final_tail.txt','w').write('')
parts.append(open(f'{here}/gen/final_end.lean').read())
open(out,'w').write('\n'.join(parts))
print(len(props))
