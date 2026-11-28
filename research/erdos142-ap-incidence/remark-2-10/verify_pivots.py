"""Regenerate and replay each fixed-pivot certificate in the manifest."""
from pathlib import Path
import argparse, hashlib, json, subprocess, tempfile
from pivot_formula import generate

here = Path(__file__).resolve().parent


def digest(f):
    with f.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()


def check(prime, rows, cadical, lean, hash_only):
    length = prime*(prime-1)+1
    pivots = {r["t"] for r in rows}
    if pivots != set(range((prime-1)//2+1)) or len(rows) != len(pivots):
        raise ValueError("missing or duplicated pivot case")
    for row in rows:
        t = row["t"]
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            cnf = work/"input.cnf"
            proof = work/"proof.lrat"
            with tempfile.TemporaryFile(mode='w+') as body:
                count = 0
                def emit(clause):
                    nonlocal count
                    body.write(' '.join(map(str,clause))+' 0\n')
                    count += 1
                nv = generate(prime,t,emit)
                body.seek(0)
                with cnf.open('w') as dest:
                    dest.write(f'p cnf {nv} {count}\n')
                    import shutil
                    shutil.copyfileobj(body,dest)
            if digest(cnf) != row["cnf_sha256"]:
                raise ValueError(f"CNF mismatch for p={prime}, t={t}")
            controls = [set(range(0,length,prime)),
                        set(range(prime-1,length,prime)) | {t*prime}]
            for holes in controls:
                generate(prime,t,lambda clause: None,holes)
            if not hash_only:
                z = subprocess.run([cadical,'-q','--lrat',cnf,proof],text=True,capture_output=True)
                if z.returncode != 20:
                    raise ValueError(f"expected UNSAT for p={prime}, t={t}")
                subprocess.run([lean,'--run',here/'replay.lean',cnf,proof],check=True)
    print(f"p={prime}, {len(pivots)} inputs and both controls checked",flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes",nargs="*",type=int)
    parser.add_argument("--cadical",default="cadical")
    parser.add_argument("--lean",default="lean")
    parser.add_argument("--hash-only",action="store_true")
    args=parser.parse_args()
    cases=json.loads((here/"pivots.json").read_text())
    requested=args.primes or sorted(map(int,cases))
    for prime in requested:
        if str(prime) not in cases:
            parser.error("prime has no complete pivot certificate")
        check(prime,cases[str(prime)],args.cadical,args.lean,args.hash_only)
