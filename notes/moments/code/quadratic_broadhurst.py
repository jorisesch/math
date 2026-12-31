"""Compare the flat families of a three-prime sweep (quadratic_sweep.py p B > out.jsonl) with Broadhurst's Types I-III,
evaluated at the two smallest sample primes q of each family. Usage: quadratic_broadhurst.py A117223_DIR out.jsonl ...
Type III quotient tests needing more than 3e7 series terms are skipped (reported as T3big)."""
"""Compare the flat families of a three-prime sweep (quadratic_sweep.py p B) with Broadhurst Types I-III,
evaluated at the two smallest sample primes q of each family. Type III quotient tests that need more than 3e7
series terms are skipped (reported as T3big)."""
import sys, json, math; sys.path.insert(0, sys.argv.pop(1))   # folder with claude_fast.py and claude_check_h2.py (A117223 work)
from multiprocessing import Pool
from claude_fast import *
src=open(__import__('os').path.join(sys.path[0],'claude_check_h2.py')).read()
exec(src[src.index('def quot_flat'):src.index('P,Q,B=')])
_qf=quot_flat
def quot_flat(p,q,s):
    if s*(p-1)*(q-1)>3*10**7: raise MemoryError('big')
    return _qf(p,q,s)
def one(args):
    p,x=args
    try:
        pass
    except: pass
    vals=[]
    for q in x['qs'][:2]:
        try: vals.append(rhs(p,q,(x['a']*q+x['b'])%(p*q)+p*q))
        except MemoryError: vals.append(('skip','T3big'))
    if not vals or all(v[0]=='skip' for v in vals): vals=[('skip','T3big')]
    else: vals=[v for v in vals if v[0]!='skip']
    return x['a'],x['b'],x['rho'],x['zero'],[v[0] for v in vals],[v[1] for v in vals]
for fn in sys.argv[1:]:
    L=[json.loads(l) for l in open(fn)]; p=L[0]['N']
    with Pool(3) as P: R=P.map(one,[(p,x) for x in L[1:]],chunksize=16)
    agree=sum(1 for r in R if len(set(r[4]))==1 and r[4][0]==r[3]); incon=[r for r in R if len(set(r[4]))>1]
    dis=[r for r in R if len(set(r[4]))==1 and r[4][0]!=r[3]]
    from collections import Counter
    sk=sum(1 for r in R if r[4][0]=='skip'); print(fn,'skipped',sk,'families',len(R),'agree',agree,'disagree',len(dis),'rhs varies',len(incon),'flat by type',Counter(r[5][0] for r in R if r[3]),dis[:3],incon[:3],flush=True)
