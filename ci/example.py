"""Direct check of the four-row example and of the table summary."""
from collections import Counter
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
levels = {}
for line in Path("levels.txt").read_text(encoding="ascii").splitlines():
    m, key, value = map(int, line.split())
    assert (m, key) not in levels
    levels[m, key] = value
assert Counter(m for m, k in levels) == {4: 3, 5: 25, 6: 334, 7: 4808, 8: 83729}
assert [max((v for (n, _), v in levels.items() if n == m), default=0)
        for m in range(2, 9)] == [0, 0, 1, 2, 2, 4, 9]


def level(packing):
    digits = []
    for i, a in enumerate(packing):
        counts = Counter(len(a & b) for j, b in enumerate(packing) if j != i)
        assert not counts[3] and not counts[4]
        digits.append(8 * counts[2] + counts[1])
    key = 0
    for d in sorted(digits):
        key = key * 64 + d
    return levels.get((len(packing), key), 0)


p = [{2, 4, 6, 8}, {1, 3, 5, 7}, {1, 2, 5, 6}, {1, 2, 3, 4}]
assert level(p) == 1
for i, allowed in enumerate([[2, 4, 6, 8, 8], [1, 3, 5, 7, 7]]):
    for v, only in zip(sorted(set(range(1, 10)) - p[i]), allowed, strict=True):
        possible = set()
        for x in p[i]:
            b = (p[i] - {x}) | {v}
            if all(len(b & a) <= 2 for j, a in enumerate(p) if j != i):
                if level(p[:i] + [b] + p[i+1:]) >= level(p):
                    possible.add(x)
        assert possible == {only}
connectors = 0
for c in combinations(range(1, 10), 4):
    touched = {i for i, row in enumerate(p) if len(set(c) & row) == 3}
    if len(touched) >= 2:
        connectors += 1
        assert touched & {2, 3}
assert connectors == 16
print("PASS. Level distribution, private replacements and all 16 example connectors.")
