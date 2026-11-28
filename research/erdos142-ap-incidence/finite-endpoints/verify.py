"""Verify AP-free extremal endpoints using upper-bound induction from width zero."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
common = here.parent / "seven-uniqueness"
sys.path.insert(0, str(common))
from interval_cnf import compile_interval


def verify(path, cadical, hash_only):
    case = json.loads(path.read_text())
    k = case["k"]
    upper = {0: 0}
    proofs = 0
    for n, (u, kind, *data) in enumerate(case["upper_bounds"], 1):
        if kind == "deletion":
            if data != [n-1] or u != upper[n-1]+1:
                raise ValueError("invalid deletion")
        elif kind == "split":
            j, = data
            if not 0 < j < n or upper[j]+upper[n-j] > u:
                raise ValueError("invalid interval partition")
        elif kind == "residues":
            d, = data
            if not 2 <= d <= n:
                raise ValueError("invalid common difference")
            q, r = divmod(n, d)
            if (d-r)*upper[q] + (r*upper[q+1] if r else 0) > u:
                raise ValueError("invalid residue partition")
        elif kind == "LRAT":
            digest, original = data
            # A larger set would contain a subset of size u+1. The n entry
            # assumes exactly this candidate size, never the bound to be proved.
            upper[n] = u+1
            cnf, _, _ = compile_interval(k, n, u+1, upper)
            with tempfile.TemporaryDirectory() as work:
                formula, proof = Path(work)/"input.cnf", Path(work)/"proof.lrat"
                cnf.to_file(str(formula))
                if hashlib.sha256(formula.read_bytes()).hexdigest() != digest:
                    raise ValueError(f"CNF digest disagrees at width {n}")
                if not hash_only:
                    z = subprocess.run([cadical,"-q","--lrat","--no-witness",formula,proof],
                                       capture_output=True,text=True)
                    if z.returncode != 20:
                        raise ValueError(f"expected UNSAT at width {n}, exit {z.returncode}")
                    subprocess.run(["lake","env","lean","--run",common/"replayLRAT.lean",
                                    formula,proof],check=True)
            proofs += 1
        else:
            raise ValueError("unknown induction step")
        upper[n] = u
    n, w = case["endpoint"], set(case["witness"])
    if n != len(upper) or len(w) != len(case["witness"]) or len(w) != upper[n-1]+1:
        raise ValueError("endpoint size mismatch")
    if not all(1 <= a <= n for a in w):
        raise ValueError("point outside interval")
    for d in range(1, (n-1)//(k-1)+1):
        for a in range(1, n-(k-1)*d+1):
            if all(a+j*d in w for j in range(k)):
                raise ValueError("endpoint witness contains a progression")
    print(f"{proofs} formula hashes matched. Endpoint r_{k}({n}) = {len(w)}; witness checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case",type=Path,nargs="?",default=here/"k15.json")
    parser.add_argument("--hash-only",action="store_true")
    parser.add_argument("--cadical",default="cadical")
    args=parser.parse_args()
    verify(args.case,args.cadical,args.hash_only)
