"""Regenerate the finite proof. Run from within the pinned Lean checkout."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

from interval_cnf import compile_interval, assert_prefix
from pysat.solvers import Cadical195

here = Path(__file__).resolve().parent

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def free(mask, n):
    for d in range(1,(n-1)//6+1):
        run = mask
        for j in range(1,7):
            run &= mask >> (j*d)
        if run:
            return False
    return True

def canonical(j):
    while j:
        if j % 7 == 6:
            return False
        j //= 7
    return True

def run(args):
    out = args.out.resolve()
    out.mkdir(exist_ok=True,parents=True)
    reference = json.loads((here/'checksums.json').read_text())
    seen = {}
    caps = {0:0}
    cadical = args.cadical
    def check(name, cnf):
        f = out/(name+'.cnf')
        cnf.to_file(str(f))
        digest = sha(f)
        if digest != reference[name]:
            raise ValueError('CNF mismatch for '+name)
        seen[name] = digest
        if args.formulas_only:
            return
        cert = out/(name+'.lrat')
        ret = subprocess.run([cadical,'-q','--lrat','--no-witness',str(f),str(cert)])
        if ret.returncode != 20:
            raise RuntimeError('Expected UNSAT for '+name)
        subprocess.run(['lake','env','lean','--run',str(here/'replayLRAT.lean'),str(f),str(cert)],check=True)
    for line in (here/'seven-witnesses.txt').read_text().splitlines():
        n,u,mask = map(int,line.split())
        assert mask.bit_length()<=n and mask.bit_count()==u and free(mask,n)
        if u != caps[n-1]+1:
            assert u == caps[n-1]
            split = any(caps[j]+caps[n-j] <= u for j in range(1,n//2+1))
            residues = False
            for d in range(2,n+1):
                a,b = divmod(n,d)
                if (d-b)*caps[a] + (b*caps[a+1] if b else 0) <= u:
                    residues = True
                    break
            if not (split or residues):
                caps[n] = u+1
                formula,_,_ = compile_interval(7,n,u+1,caps)
                check('cap-'+str(n),formula)
        caps[n] = u
    compiler = shutil.which('c++')
    subprocess.run([compiler,'-O3','-std=c++17',str(here/'enum-blocks.cpp'),'-o',str(out/'enum-blocks')],check=True)
    halves = out/'halves.txt'
    with halves.open('w') as target:
        subprocess.run([str(out/'enum-blocks'),'7','94','72',str(here/'seven-witnesses.txt')],stdout=target,check=True)
    blocks = [(int(a)<<64)|int(b) for a,b in (line.split() for line in halves.read_text().splitlines())]
    assert len(set(blocks))==len(blocks)==17178
    assert all(x.bit_count()==72 and x.bit_length()<=94 and free(x,94) for x in blocks)
    prefixes = {x % 2**47 for x in blocks}
    assert len(prefixes)==1529
    def accepts(formula,mask):
        assignments = [j if mask >> (j-1) & 1 else -j for j in range(1,95)]
        with Cadical195(bootstrap_with=formula.clauses) as solver:
            return solver.solve(assumptions=assignments)
    canonical_half = sum(1<<j for j in range(94) if canonical(j))
    positive,top,true = compile_interval(7,94,72,caps)
    assert accepts(positive,canonical_half)
    assert_prefix(positive,top,true,list(range(1,48)),prefixes,True)
    assert accepts(positive,canonical_half)
    formula,top,true = compile_interval(7,94,72,caps)
    assert_prefix(formula,top,true,list(range(1,48)),prefixes,False)
    check('prefix',formula)
    formula,top,true = compile_interval(7,94,72,caps)
    top = assert_prefix(formula,top,true,list(range(1,95,2)),prefixes,True)
    assert_prefix(formula,top,true,list(range(2,95,2)),prefixes,True)
    assert accepts(formula,canonical_half)
    exclude = [-i if canonical(i-1) else i for i in range(1,95)]
    formula.append(sorted(exclude))
    check('rigidity',formula)
    full = sum(1<<j for j in range(188) if canonical(j))
    assert full.bit_count()==144 and free(full,188)
    assert all(canonical(j)==canonical(187-j) for j in range(188))
    assert set(reference)==set(seen)
    print(f'{len(seen)} canonical CNF hashes matched; the symmetric witness has 144 points.')
    if not args.formulas_only:
        subprocess.run(['lake','env','lean',str(here/'seven-rigidity.lean')],check=True)

if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--cadical',default='cadical')
    parser.add_argument('--formulas-only',action='store_true',help='Rebuild and hash every input without solving or replaying')
    run(parser.parse_args())
