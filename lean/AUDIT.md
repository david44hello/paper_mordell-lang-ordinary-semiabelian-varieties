# Kernel axiom audit

Lean reported dependencies for 16 distinct declarations in 16 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 13.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `OrdinaryML.lemma_2_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.lemma_5_2_bezout` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.lemma_5_2_companion` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.lemma_7_1_rank_split` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec2_frobenius_persistence` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec3_1_division_hull` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec3_1_frobenius_polynomial` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec4_1_bounded_chart` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec4_2_unbounded_chart` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec4_minimal_depth` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec5_1_torsion_count` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec7_1_compositum_degree` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec7_1_perfect_degree` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec7_1_tuple_degree` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.theorem_B_from_charts` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.theorem_B_reduction` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
