# Mathematical sources

- [Ron Aharoni and Shira Zerbib](https://arxiv.org/abs/1611.07497) introduced the general packing and covering framework.
- [Alex Parker](https://arxiv.org/abs/2406.06501) proved the conjectured factor for packing numbers at most three. The private-neighbour structure and reduction by packing interactions in Section 3 build on the elementary packing observations in that paper.
- [C. Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/LINK-REDUCTION.md) gave the link reduction and the deduction for simplex decompositions. Section 2 tracks a local hypothesis in the ordered links.
- [Paul Erdős, Section IV.3](https://users.renyi.hu/~p_erdos/1981-16.pdf#page=8) records the decomposition question of Sauer. See [problem 719](https://www.erdosproblems.com/719).

The two C++ programs, Python scripts and level data were produced for this project. The GitHub Actions configuration adapts the author's [previous verification package](https://github.com/Javilop/erdos-719-large-rank/tree/126dbd6f2eb681180f7837d8fc80ca2bd547385a), copyright 2026 Javi Lopez, under MIT. Tools invoked by the workflow retain their own licences.

## Formalization

[Statement.lean](formal/Statement.lean) contains five definitions extracted from [Formal Conjectures, Finite.lean](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean). Copyright 2026 The Formal Conjectures Authors. [Apache License 2.0](formal/LICENSE-Formal-Conjectures.txt). The import list is adapted and unrelated definitions are omitted. The definitions are unchanged.

[Consequences.lean](formal/Consequences.lean) and [OrderedTransfer.lean](formal/OrderedTransfer.lean) adapt [the statement of Problem 719](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean) with explicit restrictions and hypotheses. The source retains the same attribution and licence.

The modules Base, Contacts, Packing, Decomposition, parts of Pairings, dependency scripts and verification tools reuse or adapt the author's [earlier formal proofs](https://github.com/Javilop/erdos-719-large-rank/tree/126dbd6f2eb681180f7837d8fc80ca2bd547385a), copyright 2026 Javi Lopez, under MIT except as indicated above. Lean, Mathlib and their dependencies retain their respective licences.
