-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML
public import OrdinaryML.Honest.SanityHonest

@[expose] public section

#check @OrdinaryML.Honest.theorem_A_honest
#print axioms OrdinaryML.Honest.theorem_A_honest
#check @OrdinaryML.Honest.prop_6_1_honest
#print axioms OrdinaryML.Honest.prop_6_1_honest
#check @OrdinaryML.Honest.theorem_B_honest
#print axioms OrdinaryML.Honest.theorem_B_honest
#check @OrdinaryML.Honest.formal_equations_of_closed
#print axioms OrdinaryML.Honest.formal_equations_of_closed
#check @OrdinaryML.Honest.Sanity.sanity_theorem_B_gm
#print axioms OrdinaryML.Honest.Sanity.sanity_theorem_B_gm
#check @OrdinaryML.Honest.Sanity.sanity_theorem_B_gm_proper
#print axioms OrdinaryML.Honest.Sanity.sanity_theorem_B_gm_proper
#check @OrdinaryML.Honest.Sanity.gmModuleM_ne_bot
#print axioms OrdinaryML.Honest.Sanity.gmModuleM_ne_bot
#check @OrdinaryML.Honest.Sanity.gmModuleM_infinite
#print axioms OrdinaryML.Honest.Sanity.gmModuleM_infinite
#check @OrdinaryML.theorem_A
#print axioms OrdinaryML.theorem_A
#check @OrdinaryML.sec1_finiteRank_iff
#print axioms OrdinaryML.sec1_finiteRank_iff
#check @OrdinaryML.lemma_2_1
#print axioms OrdinaryML.lemma_2_1
#check @OrdinaryML.sec2_frobenius_persistence
#print axioms OrdinaryML.sec2_frobenius_persistence
#check @OrdinaryML.sec3_1_division_hull
#print axioms OrdinaryML.sec3_1_division_hull
#check @OrdinaryML.sec3_1_frobenius_polynomial
#print axioms OrdinaryML.sec3_1_frobenius_polynomial
#check @OrdinaryML.sec4_minimal_depth
#print axioms OrdinaryML.sec4_minimal_depth
#check @OrdinaryML.sec4_1_bounded_chart
#print axioms OrdinaryML.sec4_1_bounded_chart
#check @OrdinaryML.sec4_2_unbounded_chart
#print axioms OrdinaryML.sec4_2_unbounded_chart
#check @OrdinaryML.theorem_B_reduction
#print axioms OrdinaryML.theorem_B_reduction
#check @OrdinaryML.theorem_B_from_charts
#print axioms OrdinaryML.theorem_B_from_charts
#check @OrdinaryML.theorem_B
#print axioms OrdinaryML.theorem_B
#check @OrdinaryML.sec5_1_torsion_count
#print axioms OrdinaryML.sec5_1_torsion_count
#check @OrdinaryML.lemma_5_2_companion
#print axioms OrdinaryML.lemma_5_2_companion
#check @OrdinaryML.lemma_5_2_bezout
#print axioms OrdinaryML.lemma_5_2_bezout
#check @OrdinaryML.lemma_5_1
#print axioms OrdinaryML.lemma_5_1
#check @OrdinaryML.lemma_5_2
#print axioms OrdinaryML.lemma_5_2
#check @OrdinaryML.prop_6_1
#print axioms OrdinaryML.prop_6_1
#check @OrdinaryML.lemma_5_1_baseChange
#print axioms OrdinaryML.lemma_5_1_baseChange
#check @OrdinaryML.lemma_7_1_rank_split
#print axioms OrdinaryML.lemma_7_1_rank_split
#check @OrdinaryML.lemma_7_1
#print axioms OrdinaryML.lemma_7_1
#check @OrdinaryML.sec7_1_perfect_degree
#print axioms OrdinaryML.sec7_1_perfect_degree
#check @OrdinaryML.sec7_1_tuple_degree
#print axioms OrdinaryML.sec7_1_tuple_degree
#check @OrdinaryML.sec7_1_compositum_degree
#print axioms OrdinaryML.sec7_1_compositum_degree
#check @OrdinaryML.Chart.torsion_free_of_monic
#print axioms OrdinaryML.Chart.torsion_free_of_monic
#check @OrdinaryML.Honest.GroupFacts.dense
#print axioms OrdinaryML.Honest.GroupFacts.dense
#check @OrdinaryML.Honest.GroupFacts.dense_subgroup
#print axioms OrdinaryML.Honest.GroupFacts.dense_subgroup
#check @OrdinaryML.Honest.ConstantModels.finiteQuotient
#print axioms OrdinaryML.Honest.ConstantModels.finiteQuotient
#check @OrdinaryML.Honest.ConstantModels.immersion
#print axioms OrdinaryML.Honest.ConstantModels.immersion
#check @OrdinaryML.Honest.RadicialInputs.factors
#print axioms OrdinaryML.Honest.RadicialInputs.factors
#check @OrdinaryML.Honest.exists_independent_series
#print axioms OrdinaryML.Honest.exists_independent_series
#check @OrdinaryML.Honest.SmoothChart.lift
#print axioms OrdinaryML.Honest.SmoothChart.lift
#check @OrdinaryML.Honest.extend_perfect
#print axioms OrdinaryML.Honest.extend_perfect
#check @OrdinaryML.Honest.Spread.arc
#print axioms OrdinaryML.Honest.Spread.arc
#check @OrdinaryML.Honest.OrdinaryKernels.singleSlope
#print axioms OrdinaryML.Honest.OrdinaryKernels.singleSlope
#check @OrdinaryML.Honest.AffineEvaluation.toChart
#print axioms OrdinaryML.Honest.AffineEvaluation.toChart
#check @OrdinaryML.Honest.PairReduction.kernel
#print axioms OrdinaryML.Honest.PairReduction.kernel
#check @OrdinaryML.Honest.PairReduction.division
#print axioms OrdinaryML.Honest.PairReduction.division
#check @OrdinaryML.Honest.FibreCoordinates.torsionFree
#print axioms OrdinaryML.Honest.FibreCoordinates.torsionFree
#check @OrdinaryML.Honest.LocalFactors.integral_sections
#print axioms OrdinaryML.Honest.LocalFactors.integral_sections
#check @OrdinaryML.Honest.AffineComparison.density
#print axioms OrdinaryML.Honest.AffineComparison.density
#check @OrdinaryML.Honest.AtArc.density
#print axioms OrdinaryML.Honest.AtArc.density
#check @OrdinaryML.Honest.RankInputs.ranks
#print axioms OrdinaryML.Honest.RankInputs.ranks
#check @OrdinaryML.Honest.GroupFacts.exists_torus_complement
#print axioms OrdinaryML.Honest.GroupFacts.exists_torus_complement
#check @OrdinaryML.Honest.GroupFacts.exists_abelian_complement
#print axioms OrdinaryML.Honest.GroupFacts.exists_abelian_complement
#check @OrdinaryML.Honest.WeilInputs.difference
#print axioms OrdinaryML.Honest.WeilInputs.difference
#check @OrdinaryML.Honest.SubgroupInputs.split
#print axioms OrdinaryML.Honest.SubgroupInputs.split
#check @OrdinaryML.Honest.GroupFacts.sums
#print axioms OrdinaryML.Honest.GroupFacts.sums
#check @OrdinaryML.Honest.GroupFacts.irreducible_sums
#print axioms OrdinaryML.Honest.GroupFacts.irreducible_sums
#check @OrdinaryML.Honest.GroupFacts.isOpenMap_of_surjective
#print axioms OrdinaryML.Honest.GroupFacts.isOpenMap_of_surjective
#check @OrdinaryML.Honest.GroupFacts.preimage
#print axioms OrdinaryML.Honest.GroupFacts.preimage
#check @OrdinaryML.Honest.GroupFacts.properImage
#print axioms OrdinaryML.Honest.GroupFacts.properImage
#check @OrdinaryML.Honest.ConstantModels.denseTorsion
#print axioms OrdinaryML.Honest.ConstantModels.denseTorsion
#check @OrdinaryML.Honest.ConstantModels.image
#print axioms OrdinaryML.Honest.ConstantModels.image
#check @OrdinaryML.Honest.TorsionCount.powers
#print axioms OrdinaryML.Honest.TorsionCount.powers
#check @OrdinaryML.Honest.TorsionCount.le
#print axioms OrdinaryML.Honest.TorsionCount.le
#check @OrdinaryML.Honest.RankInputs.invariants
#print axioms OrdinaryML.Honest.RankInputs.invariants
#check @OrdinaryML.Honest.FunctionRing.adjoin
#print axioms OrdinaryML.Honest.FunctionRing.adjoin
#check @OrdinaryML.Honest.FunctionRing.closedPoint
#print axioms OrdinaryML.Honest.FunctionRing.closedPoint
#check @OrdinaryML.Honest.FunctionRing.assemble
#print axioms OrdinaryML.Honest.FunctionRing.assemble
#check @OrdinaryML.Honest.HonestCitedLocal.spread
#print axioms OrdinaryML.Honest.HonestCitedLocal.spread
#check @OrdinaryML.Honest.IntegralChange.natural
#print axioms OrdinaryML.Honest.IntegralChange.natural
#check @OrdinaryML.Honest.FormalPointsInf.identify
#print axioms OrdinaryML.Honest.FormalPointsInf.identify
#check @OrdinaryML.Honest.ModelLevels.identify
#print axioms OrdinaryML.Honest.ModelLevels.identify
#check @OrdinaryML.Honest.FibreCoordinates.ordinary
#print axioms OrdinaryML.Honest.FibreCoordinates.ordinary
#check @OrdinaryML.Honest.FormalPointsInf.projections
#print axioms OrdinaryML.Honest.FormalPointsInf.projections
#check @OrdinaryML.Honest.ZImage.translate
#print axioms OrdinaryML.Honest.ZImage.translate
#check @OrdinaryML.Honest.CommonFibre.transfer
#print axioms OrdinaryML.Honest.CommonFibre.transfer
#check @OrdinaryML.Honest.FieldModel.rational_mono
#print axioms OrdinaryML.Honest.FieldModel.rational_mono
#check @OrdinaryML.Honest.FieldModel.hom_rat
#print axioms OrdinaryML.Honest.FieldModel.hom_rat
#check @OrdinaryML.Honest.FieldModel.act_closedOver
#print axioms OrdinaryML.Honest.FieldModel.act_closedOver
#check @OrdinaryML.Honest.FieldAtlas.field_le_iff
#print axioms OrdinaryML.Honest.FieldAtlas.field_le_iff
#check @OrdinaryML.Honest.algebraic_of_finite_orbit
#print axioms OrdinaryML.Honest.algebraic_of_finite_orbit
#check @OrdinaryML.Honest.fixed_in_base
#print axioms OrdinaryML.Honest.fixed_in_base
#check @OrdinaryML.Honest.FieldAtlas.torsion_algebraic
#print axioms OrdinaryML.Honest.FieldAtlas.torsion_algebraic
#check @OrdinaryML.Honest.FieldAtlas.rational_of_perfect_fixed
#print axioms OrdinaryML.Honest.FieldAtlas.rational_of_perfect_fixed
#check @OrdinaryML.Honest.FieldAtlas.finite_torsion
#print axioms OrdinaryML.Honest.FieldAtlas.finite_torsion
#check @OrdinaryML.Honest.Descent.common
#print axioms OrdinaryML.Honest.Descent.common
#check @OrdinaryML.Honest.Descent.arithmetic
#print axioms OrdinaryML.Honest.Descent.arithmetic
#check @OrdinaryML.Honest.FunctionRing.Placement.localEmbedding
#print axioms OrdinaryML.Honest.FunctionRing.Placement.localEmbedding
#check @OrdinaryML.Honest.TwoFactors.specialOrdinary
#print axioms OrdinaryML.Honest.TwoFactors.specialOrdinary
#check @OrdinaryML.Honest.spec_cancel
#print axioms OrdinaryML.Honest.spec_cancel
#check @OrdinaryML.Honest.FactorSpread.projected
#print axioms OrdinaryML.Honest.FactorSpread.projected
#check @OrdinaryML.Honest.LocalBranch.perfect
#print axioms OrdinaryML.Honest.LocalBranch.perfect
#check @OrdinaryML.Honest.LocalFactors.injective
#print axioms OrdinaryML.Honest.LocalFactors.injective
#check @OrdinaryML.Honest.LocalFactors.rationalPoints
#print axioms OrdinaryML.Honest.LocalFactors.rationalPoints
#check @OrdinaryML.Honest.SectionGerm.naturality
#print axioms OrdinaryML.Honest.SectionGerm.naturality
#check @OrdinaryML.Honest.FactorSpread.overPerfect_eq
#print axioms OrdinaryML.Honest.FactorSpread.overPerfect_eq
#check @OrdinaryML.Honest.LocalBranch.commute
#print axioms OrdinaryML.Honest.LocalBranch.commute
#check @OrdinaryML.Honest.LocalBranch.integral
#print axioms OrdinaryML.Honest.LocalBranch.integral
