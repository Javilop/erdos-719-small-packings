# Face covers for packings of size at most eight

[Javi Lopez](https://github.com/Javilop) · 17 December 2026 · [Read the paper](paper.pdf) · [C++ runs](https://github.com/Javilop/erdos-719-small-packings/actions/workflows/verify.yml) · [Lean and C++ runs](https://github.com/Javilop/erdos-719-small-packings/actions/workflows/lean.yml)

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

## Lean verification and its precise scope

The formalization separates the infinite reduction from the computer enumeration. [Consequences.lean](formal/Consequences.lean) gives four entry points in `Sauer.Small`.

| Lean theorem | Scope | Additional proof input |
| --- | --- | --- |
| `four_sets_of_check` | Theorem 1 for arbitrary four-set families | Existence of a passing table for the eight-row check |
| `erdos_719_of_check` | Ordered links in Section 2 | Same finite check |
| `erdos_719_packing_of_check` | At most eight edge-disjoint simplices | Same finite check |
| `erdos_719_through_three` | At most three in each ordered component | None beyond the stated mathematical hypotheses |

The predicate [`FiniteCheck 8 t`](formal/FiniteDomain.lean) concerns only packings of four to eight rows on `Fin 18`. The table reads the [histogram of signature digits](formal/Signature.lean). This is equivalent to supplying the sorted digits. The computational check is carried out by the standalone C++ verifier. Its execution and its correspondence to the predicate are outside Lean. The Lean results for eight therefore retain the displayed hypothesis, even when their axiom reports contain only standard axioms.

The [reduction](formal/MinimumLevel.lean) uses [one-row exchanges](formal/Rotations.lean), [private cover costs](formal/RowPrice.lean), [the two cover tests](formal/LocalCovers.lean) and [the support bound](formal/BoundPoints.lean). A connected packing surviving the one-row check uses at most $2m+1$ points. A [relabeling](formal/Pullback.lean) reserves one further point for all fresh replacements. [OrderedTransfer.lean](formal/OrderedTransfer.lean) contains the passage to higher ranks. [BuyTwo.lean](formal/BuyTwo.lean) handles at most three rows by an orientation.

To reproduce the Lean checks in a fresh checkout, use Python 3.10 or later, Git, Bash and Elan with the pinned Lean 4.33.1 toolchain. The dependency fetcher expects an empty package directory.

```bash
python3 -B ci/upstream.py --upstream
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative-lean.py
```

The [combined workflow](.github/workflows/lean.yml) checks 115 axiom reports, six deliberately altered Lean statements or proofs, and the five definitions from Formal Conjectures. It runs the C++ verification in a separate job on the same revision.

## Credits

Javi Lopez directed the project. OpenAI Codex was used extensively to develop the argument, search for prior work, implement the programs, test them and prepare the manuscript. See [mathematical sources](THIRD-PARTY-NOTICES.md), [MIT for the code](LICENSE) and [CC BY 4.0 for the manuscript and certificate](LICENSE-DATA).
