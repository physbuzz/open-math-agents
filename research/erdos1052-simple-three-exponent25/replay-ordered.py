"""Exact replay for the ordered prime-power certificate, using Python 3 and SymPy."""
import json,sys,time
from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import prod,isqrt,gcd
from functools import cache
from sympy import factorint
A=int(sys.argv[1])
@cache
def factor(n):
    fs=tuple((int(p),int(e)) for p,e in factorint(n).items())
    assert all(p>=2 and e>=1 and proved_prime(p) for p,e in fs) and prod(p**e for p,e in fs)==n
    return fs
@cache
def proved_prime(p):
    if p==2:return True
    if p<3 or p%2==0:return False
    res=factor(p-1)
    for g in range(2,p):
        if pow(g,p-1,p)==1 and all(gcd(pow(g,(p-1)//r,p)-1,p)==1 for r,_ in res):return True
    return False
def two(n):return (n & -n).bit_length()-1
def ceil(x):return -(-x.numerator//x.denominator)
def ordinary_primes(a,b):
    if b<a:return
    mark=bytearray(b-a+1)
    for d in range(2,isqrt(b)+1):
        # Marking multiples of composite d as well is harmless.
        s=max(d*d,((a+d-1)//d)*d)
        if s<=b:mark[s-a::d]=b'\1'*((b-s)//d+1)
    yield from (a+i for i,v in enumerate(mark) if not v and a+i>=2)
def smallest(p,r,L,filled):
    out=[]
    for parity in (0,1):
        if parity and (p%3==2 or any((p+1)%q==0 for q in filled)):continue
        e=max(1,r);e+=((e-parity)%2)
        while p**e<L or any(pow(p,e,q)==q-1 for q in filled):e+=2
        out.append((p**e,1 if parity==0 else two(p+1)))
    return out
count=0
def check(node,used,req,lower):
    global count
    count+=1
    if count%30000==0:print('verified',count,flush=True)
    available=A-1-sum(two(q**e+1) for q,e in used.items())
    missing={p:e for p,e in req.items() if p>3 and p not in used}
    free=available-len(missing)
    f=Fraction(4*(2**A+1),3*2**A)*prod(Fraction(q**e+1,q**e) for q,e in used.items())
    impossible=free<0 or req[3]!=1 or any(req[p]>e for p,e in used.items()) or f>2 or (f==2 and bool(missing))
    if impossible:assert node is None;return
    assert f<2
    lo=max(5,lower,ceil(f/(2-f)));filled={p for p,e in used.items() if req[p]==e}
    def possible(L):
        upper=f;slots=available
        for p,r in missing.items():
            opts=[(v,c) for v,c in smallest(p,r,L,filled) if c<=free+1]
            if not opts:return False
            v=min(a for a,b in opts);upper*=Fraction(v+1,v);slots-=min(b for a,b in opts)
        return slots>=0 and upper*Fraction(L+1,L)**slots>=2
    if not possible(lo):assert node is None;return
    assert isinstance(node,list)
    top=lo+1
    while possible(top):top*=2
    bottom=lo
    while top-bottom>1:
        mid=(top+bottom)//2
        if possible(mid):bottom=mid
        else:top=mid
    hi=bottom
    candidates=set()
    def add(q,e):
        u=q**e
        if lo<=u<=hi and q>=5 and q not in used and e>=missing.get(q,0) and (e%2==0 or q%3==1) and two(u+1)<=free+(q in missing) and all((u+1)%r for r in filled):
            candidates.add((q,e))
    if free>=2:
        for p in ordinary_primes(lo,hi):add(p,1)
        for p in ordinary_primes(5,isqrt(hi)):
            e=2
            while p**e<=hi:add(p,e);e+=1
    else:
        for p,r in missing.items():
            e=r
            while p**e<=hi:add(p,e);e+=1
        if free==1:
            # After an optional component no new odd prime can enter. Account
            # for the one power of two and every possible odd part of its successor.
            seq=[(q,None) for q in missing]+[(q,e-req[q]) for q,e in used.items() if e>req[q]]
            def divisors(i,w):
                if i==len(seq):
                    v=2*w-1
                    if v<lo:return
                    fs=factor(v)
                    if len(fs)==1 and fs[0][0] not in missing:add(*fs[0])
                    return
                q,cap=seq[i];j=0
                while 2*w-1<=hi and (cap is None or j<=cap):
                    divisors(i+1,w);w*=q;j+=1
            divisors(0,1)
    assert candidates=={(q,e) for q,e,_ in node} and len(candidates)==len(node)
    for q,e,ch in node:
        assert proved_prime(q)
        after=req.copy()
        for r,k in factor(q**e+1):
            if r>2:after[r]+=k
        check(ch,used|{q:e},after,q**e+1)
cert=json.loads(Path(__file__).with_name(f'ordered-{A}.json').read_text())
check(cert,{},Counter(dict(factor(2**A+1))),5)
print(f'Exact ordered certificate accepted for a={A}, with {count} states.',flush=True)
