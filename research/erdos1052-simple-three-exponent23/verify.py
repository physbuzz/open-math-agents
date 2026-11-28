"""Replay the a=23 interval certificate. Requires Python 3.10+ and SymPy.
SymPy proposes integer factorizations. Lucas certificates recursively verify their primes."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod, gcd
from pathlib import Path
import json
from sympy import factorint
A=23
B=360
SCALE=1<<100
cost_limit=A-1
binary=Fraction(2**A+1,2**A)*Fraction(4,3)
def ceilrat(x):return -(-x.numerator//x.denominator)
@cache
def factors(n):
    if n==1:return ()
    f=tuple((int(q),int(e)) for q,e in factorint(n).items())
    assert all(q>1 and e>0 and prime(q) for q,e in f)
    assert prod(q**e for q,e in f)==n
    return f
@cache
def prime(p):
    if p==2:return True
    if p<2 or p%2==0:return False
    ps=factors(p-1)
    for g in range(2,p):
        if pow(g,p-1,p)==1 and all(gcd(pow(g,(p-1)//r,p)-1,p)==1 for r,_ in ps):return True
    return False
small=tuple(p for p in range(5,B+1) if all(p%d for d in range(2,int(p**.5)+1)))
def vcost(q,e):
    if e%2==0:return 1
    t=q+1;k=0
    while t%2==0:t//=2;k+=1
    return k
def fixed_product(yes):
    return binary*prod(Fraction(p**e+1,p**e) for p,e in yes.items())
def choices(p,req,yes,no,spent,lower):
    # Each parity has constant two-adic cost. Its first possible exponent dominates
    # every later exponent in abundance. Odd powers of residue-two primes would
    # contribute another factor of 3, already fully supplied by the binary seed.
    if p in yes:return [yes[p]] if yes[p]>=req.get(p,0) else []
    banned=no.get(p,())
    def possible(e):
        return e not in banned and p**e>=lower and all(pow(p,e,r)!=r-1 for r in spent)
    result=[] if req.get(p,0) else [0]
    if req.get(p,0)<=1 and p%3==1 and possible(1):result.append(1)
    for parity in (0,1):
        if parity and (p%3==2 or any((p+1)%q==0 for q in spent)):continue
        e=max(2,req.get(p,0))
        if e%2!=parity:e+=1
        while not possible(e):e+=2
        result.append(e)
    return result
def exhausted(req,yes):return tuple(q for q,e in yes.items() if req.get(q,0)>=e)
def impossible(req,yes,no):
    if req[3]>1 or any(req.get(p,0)>e for p,e in yes.items()):return True
    f=fixed_product(yes)
    if f>2:return True
    if f==2:return any(p not in yes and p!=3 for p in req)
    lower=ceilrat(f/(2-f));spent=exhausted(req,yes)
    # Integer fixed-point upper bounds rounded upwards at every multiplication.
    dp={0:SCALE}
    for p in sorted(set(small)|set(req)|set(yes)):
        if p==3:continue
        es=choices(p,req,yes,no,spent,lower)
        opts={}
        for e in es:
            c=vcost(p,e) if e else 0
            denom=p**e
            opts[c]=max(opts.get(c,0),SCALE+(-(-SCALE//denom) if e else 0))
        new={}
        for c,u in opts.items():
            for old,v in dp.items():
                if c+old<=cost_limit:
                    new[c+old]=max(new.get(c+old,0),(u*v+SCALE-1)//SCALE)
        dp=new
        if not dp:return True
    return all(binary*Fraction(v,SCALE)*Fraction(B+2,B+1)**(cost_limit-c)<2 for c,v in dp.items())
def extra_window(req,yes,no):
    unknown=set(req)-{3}-set(yes)
    rem=cost_limit-len(unknown)-sum(vcost(q,e) for q,e in yes.items())
    if rem<0 or any(req.get(q,0)>e for q,e in yes.items()):return set()
    f=fixed_product(yes)
    if f>=2:
        assert f>2 or unknown
        return set()
    lower=ceilrat(f/(2-f))
    spent=exhausted(req,yes);u=f
    for p in unknown:
        es=[e for e in choices(p,req,yes,no,spent,lower) if vcost(p,e)<=rem+1]
        if not es:return set()
        u*=1+Fraction(1,p**min(es))
    assert u<2
    if rem==0:return set()
    # If the least extra prime power is x, its companions are all at least x.
    # Therefore f*(1+1/x) <= 2 <= u*(1+1/x)^rem.
    cap=int((2**rem-1)*u/(2-u))
    lo,hi=0,cap+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if u*(mid+1)**rem>=2*mid**rem:lo=mid
        else:hi=mid
    out=set()
    for x in range(max(5,lower),lo+1):
        fs=factors(x)
        if len(fs)!=1:continue
        q,e=fs[0]
        if q<5 or q in req or q in yes or e in no.get(q,()):continue
        if vcost(q,e)>rem or (q%3==2 and e%2):continue
        if any(pow(q,e,r)==r-1 for r in spent):continue
        out.add((q,e))
    return out
visits=0
def check(t,req,yes,no):
    global visits
    visits+=1
    if t is None:
        assert impossible(req,yes,no),(req,yes,no)
        return
    def present(q,e,child):
        assert q>=5 and prime(q) and e>0 and q not in yes
        later=req.copy()
        for r,b in factors(q**e+1):
            if r!=2:later[r]+=b
        check(child,later,yes|{q:e},no)
    if isinstance(t[0],str):
        expected=extra_window(req,yes,no)
        assert {(q,e) for q,e,_ in t[1]}==expected
        for q,e,child in t[1]:present(q,e,child)
    else:
        q,e,left,right=t
        present(q,e,left)
        check(right,req,yes,no|{q:no.get(q,())+(e,)})
if __name__=='__main__':
    case=json.loads(Path(__file__).with_name('cert-23-360.json').read_text())
    check(case,Counter(dict(factors(2**A+1))),{}, {})
    print(f'Exact independent replay accepted {visits} nodes for a={A}.')
