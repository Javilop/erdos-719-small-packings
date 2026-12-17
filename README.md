# Face covers for packings of size at most eight

[Javi Lopez](https://github.com/Javilop) · 17 December 2026 · [Read the paper](paper.pdf) · [Verification runs](https://github.com/Javilop/erdos-719-small-packings/actions/workflows/verify.yml)

Let $F$ be any finite family of four-element sets. Write $\nu$ for the largest number of members one can select with no shared triple and $\tau$ for the least number of triples that cover all members by containment.

**Theorem 1.** If $\nu\le 8$, then $\tau\le 3\nu$. The constant is attained by disjoint copies of the family of all four-sets on five points.

This gives the four-uniform case of the [Aharoni–Zerbib bound](https://arxiv.org/abs/1611.07497) for packing numbers up to eight. [Alex Parker](https://arxiv.org/abs/2406.06501) proved the conjectured factor for packing numbers up to three in general uniformity.

**Application to [Erdős #719](https://www.erdosproblems.com/719).** For every $r\ge 3$ and every order, the Erdős–Sauer decomposition bound holds if the maximum number of edge-disjoint simplices is at most eight. Section 2 proves the stronger ordered-link version. In an ordering of the vertices, group simplex vertex sets by their first $r-3$ vertices. Keep the four remaining vertices of each. Within each group, join four-sets that share a triple. It suffices that each resulting component has packing number at most eight. The total packing number can be arbitrarily large under this condition. This is a partial result on #719.

## Reproduce the computer-assisted proof

The mathematical reduction is in the [six-page paper](paper.pdf). A minimum-level choice among maximum packings restricts the possible one-row exchanges. The [standalone C++20 verifier](src/verify.cpp) reads the [level table](levels.txt) as an arbitrary proposed integer function. It regenerates the connected configurations, tests the local cover implications for each, and stops on a failed check. The finite proof uses ordinary integer computations in C++. The result does not rely on the program that found the levels.

Run from the root of the checkout on a 64-bit platform with a C++20 compiler and Python 3.10 or later. The last argument is the number of threads, from 1 to 32. Keep assertions enabled.

```bash
sha256sum --check SHA256SUMS
c++ -O3 -std=c++20 -pthread src/verify.cpp -o verify
./verify levels.txt 4
python3 -B ci/example.py
python3 -B ci/negative.py ./verify levels.txt 4
```

On macOS use `shasum -a 256 -c SHA256SUMS`. The last two commands check the worked example and deliberately remove one packing size at a time from the table. The verifier must reject each of those five modified tables in its local checks, even when supplied without a checksum.

| Packing size | Presentations checked | Signatures at positive level | Maximum level |
| ---: | ---: | ---: | ---: |
| 2 | 1 | 0 | 0 |
| 3 | 6 | 0 | 0 |
| 4 | 39 | 3 | 1 |
| 5 | 568 | 25 | 2 |
| 6 | 17,421 | 334 | 2 |
| 7 | 897,273 | 4,808 | 4 |
| 8 | 11,098,702 | 83,729 | 9 |

The eight-row count allows repeated presentations. A removable row with maximum signature digit among removable rows can always be chosen last. The verifier tests removability in the eight-row graph. The generator uses a weaker necessary test involving the seven-row parent, so it checks more presentations.

## Regenerate the data separately

The optional [search program](src/generate.cpp) uses an independent incidence representation, enumerator and covering search. It requires GCC or Clang with 128-bit integer support. The following commands reproduce the certificate exactly.

```bash
c++ -O3 -std=c++20 -pthread src/generate.cpp -o generate
./generate 4
cmp generated.txt levels.txt
```

The [workflow](.github/workflows/verify.yml) runs both paths. To typeset the paper from [source](paper.tex) run `tectonic paper.tex`.

## Credits

Javi Lopez directed the project. OpenAI Codex was used extensively to develop the argument, search for prior work, implement the programs, test them and prepare the manuscript. See [mathematical sources](THIRD-PARTY-NOTICES.md), [MIT for the code](LICENSE) and [CC BY 4.0 for the manuscript and certificate](LICENSE-DATA).
