"""A fixed-pivot covering CNF on [0,p(p-1)].

The pivot is tp. Every other hole is the unique selected point in one of
p-1 blocks of length p, using [0,tp) on the left and (tp,p(p-1)] on the
right. A run of d such blocks on either side is an interval of dp positions.
Its d holes must represent all congruence classes mod d, since each class
is a p-term progression. The binary clauses encode some pair collisions.
"""
from functools import lru_cache

def generate(p,t,emit,control=None):
    n=p*(p-1)+1
    center=t*p
    # Number x+1 denotes the point x. Auxiliary variables are prefix ORs.
    latest=n
    values=None if control is None else [False]+[v in control for v in range(n)]
    def clause(*row):
        if values is not None and not any(values[abs(lit)]==(lit>0) for lit in row):
            raise ValueError(f'Control fails a clause {row}')
        emit(row)
    clause(center+1)
    for side in (range(t),range(t,p-1)):
        blocks=[]
        for i in side:
            start=i*p+(i>=t)
            row=range(start+1,start+p+1)
            blocks.append(row)
            clause(*row)
            previous=None
            saw=False
            for pos in row:
                saw=saw or (values is not None and values[pos])
                latest+=1
                if values is not None: values.append(saw)
                clause(-pos,latest)
                if previous is None:clause(-latest,pos)
                else:
                    clause(-previous,latest)
                    clause(-previous,-pos)
                    clause(-latest,previous,pos)
                previous=latest
        for gap in range(1,min(4,len(blocks))):
            # For each pair of rows, test the permissible common divisors.
            for delta in range(1,(gap+1)*p):
                if not any(delta%d==0 for d in range(gap+1,len(blocks)+1)):
                    continue
                for a,b in zip(blocks,blocks[gap:]):
                    for x in range(max(a.start,b.start-delta),min(a.stop,b.stop-delta)):
                        clause(-x,-(x+delta))
    # A small subset of the APs suffices in the negative tests. Include
    # all small steps and the large steps close to p to enforce the boundaries.
    for d in sorted(({1,2,3,4,5,7,p-3,p-2,p-1,p} & set(range(1,p+1)))):
        for a in range(n-(p-1)*d):
            row=range(a+1,a+1+p*d,d)
            if center+1 not in row:clause(*row)
    if control is None:
        for r in range(p):clause(*[-(a+1) for a in range(r,n,p)])
    return latest
