"""Exercise the local proof search with deliberately weakened tables."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if len(sys.argv) != 4:
    raise SystemExit("usage: negative.py ./verify levels.txt threads")
checker, filename, threads = sys.argv[1:]
lines = Path(filename).read_text(encoding="ascii").splitlines(True)
seen = set()
sizes = {}
for row in lines:
    m, key, level = map(int, row.split())
    if not (4 <= m <= 8 and 0 <= key < 64**m and 1 <= level <= 9):
        raise SystemExit("bad certificate row")
    if (m, key) in seen:
        raise SystemExit("duplicate signature")
    seen.add((m, key))
    sizes[m] = sizes.get(m, 0) + 1
if len(seen) != 88899:
    raise SystemExit("unexpected certificate size")
print("Positive levels by packing size", sizes)

with tempfile.TemporaryDirectory() as name:
    bad = Path(name) / "modified.txt"
    # This bypasses all hashes. The local verification itself must fail.
    for m in range(4, 9):
        bad.write_text("".join(row for row in lines if not row.startswith(f"{m} ")),
                       encoding="ascii")
        out = subprocess.run([checker, str(bad), threads], capture_output=True,
                             text=True, timeout=600)
        # Require exactly one complete line, even with multiple workers.
        pattern = rf"REJECT m={m} signature=(\d+) level=0, rows(?: \d+){{{m}}}\n"
        match = re.fullmatch(pattern, out.stderr)
        if out.returncode != 1 or not match or (m, int(match[1])) not in seen:
            raise SystemExit(f"unexpected outcome for m={m}: {out}")
        print(f"Removal test for m={m} rejected as expected")
print("PASS. Rejected five incomplete certificates in the local checks.")
