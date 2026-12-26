# Kernel axiom audit

Lean reported dependencies for 97 distinct declarations in 61 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `OrdinaryML.Chart.torsion_free_of_monic` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.AffineComparison.density` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.AffineEvaluation.toChart` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.AtArc.density` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.CommonFibre.transfer` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.ConstantModels.denseTorsion` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.ConstantModels.finiteQuotient` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.ConstantModels.image` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.ConstantModels.immersion` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.Descent.arithmetic` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.Descent.common` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FactorSpread.overPerfect_eq` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FactorSpread.projected` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FibreCoordinates.ordinary` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FibreCoordinates.torsionFree` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FieldAtlas.field_le_iff` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FieldAtlas.finite_torsion` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FieldAtlas.rational_of_perfect_fixed` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FieldAtlas.torsion_algebraic` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FieldModel.act_closedOver` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FieldModel.hom_rat` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FieldModel.rational_mono` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FormalPointsInf.identify` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FormalPointsInf.projections` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FunctionRing.Placement.localEmbedding` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FunctionRing.adjoin` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FunctionRing.assemble` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.FunctionRing.closedPoint` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.GroupFacts.dense` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.GroupFacts.dense_subgroup` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.GroupFacts.exists_abelian_complement` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.GroupFacts.exists_torus_complement` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.GroupFacts.irreducible_sums` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.GroupFacts.isOpenMap_of_surjective` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.GroupFacts.preimage` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.GroupFacts.properImage` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.GroupFacts.sums` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.HonestCitedLocal.spread` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.IntegralChange.natural` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.LocalBranch.commute` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.LocalBranch.integral` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.LocalBranch.perfect` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.LocalFactors.injective` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.LocalFactors.integral_sections` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.LocalFactors.rationalPoints` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.ModelLevels.identify` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.OrdinaryKernels.singleSlope` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.PairReduction.division` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.PairReduction.kernel` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.RadicialInputs.factors` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.RankInputs.invariants` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.RankInputs.ranks` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.Sanity.sanity_theorem_B_gm` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.Sanity.sanity_theorem_B_gm_proper` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.SectionGerm.naturality` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.SmoothChart.lift` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.Spread.arc` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.SubgroupInputs.split` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.TorsionCount.le` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.TorsionCount.powers` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.TwoFactors.specialOrdinary` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.WeilInputs.difference` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.ZImage.translate` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.algebraic_of_finite_orbit` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.continuous_coord_smul_inf` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.exists_independent_series` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.extend_perfect` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.fixed_in_base` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.formal_equations_of_closed` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.prop_6_1_honest` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `OrdinaryML.Honest.spec_cancel` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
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
