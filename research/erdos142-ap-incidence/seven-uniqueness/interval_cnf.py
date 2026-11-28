"""Affine interval-counter CNF for sets of exactly m points in [1,n].

Membership variables are numbered 1..n. For a residue class modulo d,
a counter ge(t) records whether its standing prefix has at least t points.
Previously certified extrema bound every affine window. The two inequalities
for adjoining a position and the inequalities coupling parity subcounts are
satisfied by any actual set when the counters have their stated values.
Each k-term arithmetic progression contributes a clause excluding full
membership. There is no symmetry-breaking constraint.
"""
from pysat.formula import CNF


def compile_interval(k, n, m, r):
    f=CNF();true=n+1;top=true;f.append([true])
    def clause(*ls):
     if true in ls:return
     z={x for x in ls if x!=-true}
     if any(-x in z for x in z):return
     f.append(sorted(z))
    class Counter:
     def __init__(self,lo,hi):
      nonlocal top
      self.lo=lo;self.hi=hi
      self.indices=list(range(top+1,top+1+hi-lo));top+=hi-lo
     def ge(self,t):
      if t<=self.lo:return true
      if t>self.hi:return -true
      return self.indices[t-self.lo-1]
    def combine(a,b,c):
     for i in range(a.lo,a.hi+1):
      for j in range(b.lo,b.hi+1):
       clause(-a.ge(i),-b.ge(j),c.ge(i+j))
       clause(a.ge(i+1),b.ge(j+1),-c.ge(i+j+1))
    groups={}
    for d in (1,2,3,4,5,6,8,10):
     seqs=[list(range(q+1,n+1,d)) for q in range(d)]
     caps=sum(r[len(s)] for s in seqs)
     for q,seq in enumerate(seqs):
      length=len(seq);lowtotal=max(0,m-caps+r[length]);previous=None
      if d==1:lowtotal=m
      counters=[]
      for j in range(length+1):
       lo=max(0,lowtotal-r[length-j]);hi=min(r[j],m)
       if d==1 and j==length:hi=m
       if lo>hi:raise ValueError(('bounds exceed',k,n,m,d,q,j,lo,hi))
       cur=Counter(lo,hi);counters.append(cur)
       for t in range(lo+2,hi+1):clause(-cur.ge(t),cur.ge(t-1))
       if previous is not None:
        v=seq[j-1]
        for t in range(min(previous.lo,lo),max(hi,previous.hi)+2):
         clause(-previous.ge(t),cur.ge(t));clause(-v,-previous.ge(t-1),cur.ge(t))
         clause(-cur.ge(t),v,previous.ge(t));clause(-cur.ge(t),previous.ge(t-1))
       previous=cur
      groups[d,q]=counters
      for j in range(k,length+1):
       for w in range(k,j+1):
        if w<j and r[w+1]==r[w]:continue
        a,b=counters[j-w],counters[j]
        for t in range(a.lo,a.hi+2):clause(-b.ge(t+r[w]),a.ge(t))
    # Couple unary prefix representations on nested residue classes.
    for d in (1,2,3,4,5):
     for q in range(d):
      parent=groups[d,q]
      for j in range(len(parent)):
       if j%6 and j<len(parent)-1:continue
       combine(groups[2*d,q][(j+1)//2],groups[2*d,q+d][j//2],parent[j])
    for d in range(1,(n-1)//(k-1)+1):
     for i in range(1,n-(k-1)*d+1):clause(*[-i-j*d for j in range(k)])
    return f, top, true


def assert_prefix(f, top, true, positions, words, accepted):
    """Add a reduced ordered decision diagram for membership or its negation."""
    cells = {}
    def clause(*xs):
        if true in xs:
            return
        ys = {x for x in xs if x != -true}
        if not any(-x in ys for x in ys):
            f.append(sorted(ys))
    def visit(j, values):
        nonlocal top
        if not values:
            return -true
        if j == len(positions):
            return true
        low = visit(j+1, [v >> 1 for v in values if v % 2 == 0])
        high = visit(j+1, [v >> 1 for v in values if v % 2 == 1])
        if low == high:
            return low
        key = j, low, high
        if key in cells:
            return cells[key]
        top += 1
        z = top
        cells[key] = z
        x = positions[j]
        clause(x, -z, low)
        clause(x, z, -low)
        clause(-x, -z, high)
        clause(-x, z, -high)
        return z
    root = visit(0, sorted(set(words)))
    clause(root if accepted else -root)
    return top
