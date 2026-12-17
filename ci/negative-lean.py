"""Verify that weakening critical hypotheses breaks the supplied proofs."""
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory

formal = Path(__file__).resolve().parents[1] / "formal"
cases = [
    ("private swap", "Rotations", "h M ≤ h N", "h M < h N"),
    ("cover budget", "LocalCovers", "≤ 3*M.card", "≤ 4*M.card"),
    ("orientation", "BuyTwo", "size : M.card ≤ 3", "size : M.card ≤ 4"),
    ("connector support", "BoundPoints", "≤ 2*M.card+1", "≤ 2*M.card"),
    ("packing cap", "Consequences", "M.card ≤ 8 →", "M.card ≤ 9 →"),
    ("conclusion", "Consequences", "D.card ≤ Hypergraph.", "D.card < Hypergraph."),
]
with TemporaryDirectory(dir=formal) as folder:
    file = Path(folder) / "Negative.lean"
    for label, module, old, new in cases:
        original = (formal / (module + ".lean")).read_text()
        assert old in original
        file.write_text(original.replace(old, new))
        p = sp.run(["lake", "env", "lean", str(file.relative_to(formal))],
                   cwd=formal, text=True, capture_output=True)
        detail = p.stdout + p.stderr
        if p.returncode == 0 or "error" not in detail or "unknown module" in detail or "unexpected token" in detail:
            raise RuntimeError(f"Unexpected result for {label}:\n{detail}")
        print(f"Rejected edit to {label} as expected.", flush=True)
