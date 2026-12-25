# Kernel axiom audit

Lean reported dependencies for 31 distinct declarations in 35 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `OrdinaryML.Honest.Sanity.sanity_theorem_B_gm` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.Sanity.sanity_theorem_B_gm_proper` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.continuous_coord_smul_inf` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.formal_equations_of_closed` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.prop_6_1_honest` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.theorem_A_honest` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.theorem_B_honest` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.lemma_2_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.lemma_5_1` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.lemma_5_1_baseChange` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.lemma_5_2` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.lemma_5_2_bezout` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.lemma_5_2_companion` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.lemma_7_1` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.lemma_7_1_rank_split` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.prop_6_1` | 9, 12, 24, 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec1_finiteRank_iff` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec2_frobenius_persistence` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec3_1_division_hull` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec3_1_frobenius_polynomial` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec4_1_bounded_chart` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec4_2_unbounded_chart` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec4_minimal_depth` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec5_1_torsion_count` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec7_1_compositum_degree` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec7_1_perfect_degree` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.sec7_1_tuple_degree` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.theorem_A` | 2, 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.theorem_B` | 7, 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.theorem_B_from_charts` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.theorem_B_reduction` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
