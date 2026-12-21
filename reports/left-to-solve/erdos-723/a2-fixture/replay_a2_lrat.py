
"""Reproduce the synthetic fixture's UNSAT run and independently check an LRAT trace."""
from pathlib import Path
import gzip
import hashlib
import subprocess
import sys

CNF_HASH = "be226c305a92ea03aabc9af937dbdb95c16b58ad372a173e7ab493b769064590"

def replay(solver, out):
    fixture = Path(__file__).resolve().parent
    out.mkdir(parents=True, exist_ok=True)
    cnf = out / "A2Fixture.exact.cnf"
    proof = out / "A2Fixture.exact.lrat"
    data = gzip.decompress((fixture / "A2Fixture.cnf.gz").read_bytes())
    if hashlib.sha256(data).hexdigest() != CNF_HASH:
        raise ValueError("fixture CNF digest mismatch")
    cnf.write_bytes(data)
    proof.unlink(missing_ok=True)
    solver_result = subprocess.run(
        [solver, "--lrat", "--no-binary", str(cnf), str(proof)],
        capture_output=True, text=True, timeout=300,
    )
    if (solver_result.returncode != 20 or "s UNSATISFIABLE" not in solver_result.stdout.splitlines()
            or not proof.is_file() or not proof.stat().st_size):
        raise RuntimeError("solver did not produce an UNSAT result with an LRAT trace")
    digest = hashlib.sha256()
    with proof.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    print(f"LRAT_SHA256={digest.hexdigest()}", flush=True)
    subprocess.run(["lean", "--trust=0", "--run", str(fixture / "CheckA2FixtureLRAT.lean"),
                    str(cnf), str(proof)], check=True, timeout=300)

if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: python replay_a2_lrat.py PATH_TO_CADICAL OUTPUT_DIR")
    replay(sys.argv[1], Path(sys.argv[2]).resolve())
