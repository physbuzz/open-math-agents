"""Check the finite covering classification in Remark 2.10 of Maran et al.
The Formula class and the residue-row counters are adapted from KoaOkano's
mixed-diagonal/verify.py at a950ef65f3, based on Deldor14's encoding.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def neg(literal):
    return not literal if type(literal) is bool else -literal


class Formula:
    def __init__(self, n, holes=None):
        self.variables = n
        self.clauses = []
        self.values = None if holes is None else [False] + [x in holes for x in range(1, n + 1)]

    def new(self, value):
        self.variables += 1
        if self.values is not None:
            self.values.append(value)
        return self.variables

    def clause(self, *literals):
        if any(value is True for value in literals):
            return
        row = tuple(value for value in literals if type(value) is not bool)
        if self.values is not None and not any(self.values[abs(v)] == (v > 0) for v in row):
            raise ValueError(f"explicit positive control falsifies clause {len(self.clauses) + 1}")
        self.clauses.append(row)

    def write(self, destination):
        with destination.open("w", encoding="ascii", newline="\n") as out:
            out.write(f"p cnf {self.variables} {len(self.clauses)}\n")
            for row in self.clauses:
                out.write(" ".join(map(str, row)) + " 0\n")


def progressions(k, n):
    for step in range(1, (n - 1) // (k - 1) + 1):
        for start in range(1, n - (k - 1) * step + 1):
            yield range(start, start + k * step, step)


def generate(k, n, budget, selected=None, holes=None):
    formula = Formula(n, holes)
    for progression in progressions(k, n):
        if selected is None or progression.step in selected:
            formula.clause(*progression)

    # Within any residue row every disjoint block of k points needs a hole.
    # The progression clauses and counters follow the residue-prefix method
    # used by Deldor14 for the adjacent prime cases of Conjecture 4.2.
    steps = range(1, (n - 1) // (k - 1) + 2) if selected is None else sorted(selected)
    for step in steps:
        rows = [list(range(start, n + 1, step)) for start in range(1, step + 1)]
        minimum = sum(len(row) // k for row in rows)
        if minimum > budget:
            formula.clause()
            return formula
        for row in rows:
            length = len(row)
            cap = budget - minimum + length // k
            if step != 1 and cap >= length:
                continue
            low = [i // k for i in range(length + 1)]
            high = [min(i, cap - (length - i) // k) for i in range(length + 1)]
            if any(hi < lo for lo, hi in zip(low, high)):
                formula.clause()
                return formula
            levels = []
            count = 0
            for i, (lo, hi) in enumerate(zip(low, high)):
                if holes is not None and i:
                    count += row[i-1] in holes
                levels.append({j: formula.new(count >= j) for j in range(lo + 1, hi + 1)})

            def at_least(i, j):
                if j <= low[i]:
                    return True
                if j > high[i]:
                    return False
                return levels[i][j]

            for i, point in enumerate(row, 1):
                for j in range(max(1, low[i-1]), high[i-1] + 3):
                    previous = at_least(i-1, j)
                    one_less = at_least(i-1, j-1)
                    current = at_least(i, j)
                    formula.clause(neg(previous), current)
                    formula.clause(neg(one_less), -point, current)
                    formula.clause(neg(current), previous, point)
                    formula.clause(neg(current), one_less)

            for start in range(length):
                for width in range(k, length-start+1, k):
                    needed = width // k
                    for j in range(low[start], high[start]+1):
                        formula.clause(neg(at_least(start, j)), at_least(start+width, j+needed))
    return formula



def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify(case, work, cadical, lean, only_hash):
    p = case["p"]
    n = p*(p-1)+1
    if n != case["n"] or p < 7 or any(p % i == 0 for i in range(2, int(p**0.5)+1)):
        raise ValueError("case parameters disagree")
    steps = case.get("differences")
    # Two independent positive controls satisfy every base clause. Blocking
    # every full class deliberately excludes both controls in the negative test.
    for holes in [set(range(1,n+1,p)), set(range(2,n+1,p)) | {1+((p-1)//2)*p}]:
        if len(holes) != p or any(holes.isdisjoint(ap) for ap in progressions(p,n)):
            raise ValueError("control is not a cover")
        generate(p, n, p, steps, holes)

    formula = generate(p, n, p, steps)
    for a in range(1,p+1):
        formula.clause(*[-i for i in range(a,n+1,p)])
    cnf, proof = work / f"p{p}.cnf", work / f"p{p}.lrat"
    formula.write(cnf)
    del formula
    if digest(cnf) != case["cnf_sha256"]:
        raise ValueError("CNF digest disagrees")
    if only_hash:
        print(f"p={p} controls and CNF digest verified", flush=True)
        return
    result = subprocess.run([cadical,"-q","--lrat",cnf,proof],capture_output=True,text=True)
    if result.returncode != 20:
        raise ValueError(f"expected UNSAT, exit={result.returncode}")
    # A solver may give a different valid proof in a different build.
    subprocess.run([lean,"--run",ROOT/"replay.lean",cnf,proof],check=True)
    print(f"p={p}, {n} distinct covers of cardinality {p}. Trace digest {digest(proof)}",flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes",type=int,nargs="*")
    parser.add_argument("--cadical",default="cadical")
    parser.add_argument("--lean",default="lean")
    parser.add_argument("--hash-only",action="store_true")
    args = parser.parse_args()
    cases = json.loads((ROOT/"cases.json").read_text())
    selected = set(args.primes) if args.primes else {c["p"] for c in cases}
    if selected - {c["p"] for c in cases}:
        parser.error("no recorded check for a requested prime")
    for case in cases:
        if case["p"] in selected:
            with tempfile.TemporaryDirectory() as d:
                verify(case,Path(d),args.cadical,args.lean,args.hash_only)
