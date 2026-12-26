-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.SubgroupSplit
public import OrdinaryML.Honest.Complements
public import OrdinaryML.Honest.ConstantDescent
public import OrdinaryML.Honest.WeilDifference
public import OrdinaryML.Honest.RankTransfer
public import OrdinaryML.Honest.Radicial
public import OrdinaryML.Honest.ImageFacts

/-! # Global geometry and the passage to the pointwise proof -/

@[expose] public section
open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
namespace OrdinaryML.Honest

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]

/-- Background geometry on group schemes. The specialization to the
pointwise argument below supplies the derived facts about torsion and
the torus and abelian factors. -/
structure SemiabelianFoundations extends GroupFacts p L where
  torsionFacts : TorsionInputs p L
  constantModels : ConstantModels p L
  rankData : RankInputs p L toGroupFacts
  weil : WeilInputs p L toGroupFacts
  radicial : RadicialInputs p L toGroupFacts

/-- Construct the concrete `SAWorld p L` whose objects are real Mathlib `SemiabelianVariety L`s,
whose points are real `RationalPoints G` with honest Zariski topology, whose morphisms are real
group-scheme homomorphisms, and whose `IsSpecial` is **definitionally equal** to
`SemiabelianVariety.IsSpecial p`. -/
noncomputable def SemiabelianFoundations.toSAWorld
    (F : SemiabelianFoundations p L) : SAWorld p L where
  Obj := SemiabelianVariety L
  Pt G := SemiabelianVariety.RationalPoints G
  instAddCommGroup _ := inferInstance
  instTopologicalSpace _ := inferInstance
  Hom G H := SemiabelianVariety.Hom G H
  hom f := SemiabelianVariety.mapPoints f
  noetherianSpace _ := inferInstance
  t1Space _ := inferInstance
  irreducibleSpace := F.irreducibleSpace
  continuous_add_left G a := SemiabelianVariety.continuous_add_left G a
  continuous_neg G := SemiabelianVariety.continuous_neg G
  continuous_hom f := SemiabelianVariety.continuous_mapPoints f
  IsImmersion j := IsClosedImmersion j.hom.hom.left
  injective_of_isImmersion j hj := SemiabelianVariety.injective_of_isClosedImmersion j hj
  isClosedEmbedding_of_isImmersion j hj := SemiabelianVariety.isClosedEmbedding_of_isClosedImmersion j hj
  IsConstant G := SemiabelianVariety.IsConstant p G
  ConstClosed G := SemiabelianVariety.ConstClosed p G
  isClosed_of_constClosed G X hX := SemiabelianVariety.isClosed_of_constClosed p G X hX
  univ_constClosed G hG := SemiabelianVariety.univ_constClosed p G hG
  comp f g := f ≫ g
  hom_comp f g := SemiabelianVariety.mapPoints_comp f g
  add f g := SemiabelianVariety.addHom f g
  hom_add f g := SemiabelianVariety.mapPoints_addHom f g
  prod := F.prod
  fst := F.fst
  snd := F.snd
  inl := F.inl
  inr := F.inr
  hom_fst_inl := F.hom_fst_inl
  hom_snd_inl := F.hom_snd_inl
  hom_fst_inr := F.hom_fst_inr
  hom_snd_inr := F.hom_snd_inr
  hom_inl_add_inr := F.hom_inl_add_inr
  exists_image := F.exists_image
  abDim G := G.abDim
  pRank G := G.pRank p
  pRank_le_abDim := F.pRank_le_abDim
  exists_complement_ranks := F.rankData.ranks
  IsTorus G := GroupScheme.IsTorus G.toGroupScheme
  IsAbelian G := G.IsAbelian
  zsmulHom G n := SemiabelianVariety.zsmulHom G n
  hom_zsmulHom G n x := SemiabelianVariety.mapPoints_zsmulHom G n x
  isAbelian_of_surjective := F.isAbelian_of_surjective
  finite_inter_torus_abelian := F.finite_inter_torus_abelian
  exists_frobenius_torus_abelian := F.weil.difference
  immersion_torus_abelian_split := F.subgroupFacts.split F.toGroupFacts
  exists_torus_complement := F.exists_torus_complement
  exists_abelian_complement := F.exists_abelian_complement
  isConstant_prod := F.isConstant_prod
  isConstant_of_isImmersion := F.constantModels.immersion F.toGroupFacts F.torsionFacts
  divisible := F.divisible
  subset_closure_torsion_of_closed_subgroup := F.toGroupFacts.dense_subgroup F.torsionFacts
  subset_closure_torsion_of_constClosed := F.constantModels.denseTorsion
  isOpenMap_of_surjective := F.isOpenMap_of_surjective
  isClosedMap_of_finite_ker := F.isClosedMap_of_finite_ker
  image_ne_image_of_finite_ker := GroupFacts.properImage
  image2_add_subset_closure := GroupFacts.sums
  isIrreducible_image2_add := GroupFacts.irreducible_sums
  exists_quotient := F.exists_quotient
  exists_identityComponent := F.exists_identityComponent
  exists_factor := F.exists_factor
  isIrreducible_preimage ρ i hs hi _ := F.toGroupFacts.preimage ρ i hs hi
  isConstant_quotient_of_finite := F.constantModels.finiteQuotient
  constClosed_closure_image := F.constantModels.image
  exists_frobenius_factor := F.radicial.factors F.constantModels
  stabQuotObj := F.stabQuotObj
  stabQuot := F.stabQuot
  stabQuot_surjective := F.stabQuot_surjective
  mem_ker_stabQuot := F.mem_ker_stabQuot
  exists_isogeny_reverse := F.exists_isogeny_reverse

/-- Equivalence between the presentation-independent `SemiabelianVariety.IsOrdinary p G` and
`(F.toSAWorld p L).IsOrdinary G` (proved from Barsotti–Chevalley quotient uniqueness). -/
theorem SemiabelianVariety.isOrdinary_iff (F : SemiabelianFoundations p L)
    (G : SemiabelianVariety L) :
    G.IsOrdinary p ↔ (F.toSAWorld p L).IsOrdinary G := by
  constructor
  · rintro ⟨T, B, i, π, hT, hπ, hpb, hord⟩
    obtain ⟨hdim, hpr⟩ := F.abQuot_invariants_unique G T B i π hT hπ hpb
    change G.pRank p = G.abDim
    rw [← hpr, ← hdim]
    exact hord
  · intro hord
    let T := G.isSemiabelian.choose
    let B := G.isSemiabelian.choose_spec.choose
    let i := G.isSemiabelian.choose_spec.choose_spec.choose
    let π := G.isSemiabelian.choose_spec.choose_spec.choose_spec.choose
    obtain ⟨hT, hπ, hpb⟩ := G.isSemiabelian.choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨T, B, i, π, hT, hπ, hpb, hord⟩

/-- Bridge from the presentation-independent scheme predicate `SemiabelianVariety.InClass p G` to
`(F.toSAWorld p L).InClass G`, constructed explicitly via the real group-scheme homomorphism
`addHom (F.fst ≫ iA) (F.snd ≫ iC) ≫ f : F.prod A C ⟶ G`. -/
theorem SemiabelianVariety.InClass.toSAWorld (F : SemiabelianFoundations p L)
    {G : SemiabelianVariety L} (hG : SemiabelianVariety.InClass p G) :
    (F.toSAWorld p L).InClass G := by
  obtain ⟨A, C, P, pA, pC, iA, iC, f, hA, hC, hpAiA, hpCiA, hpAiC, hpCiC, hrecon, hf_surj, hf_fin⟩ :=
    hG
  let h : SemiabelianVariety.Hom (F.prod A C) P :=
    SemiabelianVariety.addHom (F.fst ≫ iA) (F.snd ≫ iC)
  let gInv : SemiabelianVariety.RationalPoints P → SemiabelianVariety.RationalPoints (F.prod A C) :=
    fun z => SemiabelianVariety.mapPoints F.inl (SemiabelianVariety.mapPoints pA z) +
      SemiabelianVariety.mapPoints F.inr (SemiabelianVariety.mapPoints pC z)
  have hleft : Function.LeftInverse gInv (SemiabelianVariety.mapPoints h) := fun z => by
    have hmap : SemiabelianVariety.mapPoints h z =
        SemiabelianVariety.mapPoints iA (SemiabelianVariety.mapPoints F.fst z) +
          SemiabelianVariety.mapPoints iC (SemiabelianVariety.mapPoints F.snd z) := by
      simp [h, SemiabelianVariety.mapPoints_addHom, SemiabelianVariety.mapPoints_comp]
    dsimp only [gInv]
    rw [hmap, map_add (SemiabelianVariety.mapPoints pA), map_add (SemiabelianVariety.mapPoints pC),
      hpAiA, hpAiC, add_zero, hpCiA, hpCiC, zero_add]
    exact F.hom_inl_add_inr z
  have hright : Function.RightInverse gInv (SemiabelianVariety.mapPoints h) := fun z => by
    have hmap : SemiabelianVariety.mapPoints h (gInv z) =
        SemiabelianVariety.mapPoints iA (SemiabelianVariety.mapPoints F.fst (gInv z)) +
          SemiabelianVariety.mapPoints iC (SemiabelianVariety.mapPoints F.snd (gInv z)) := by
      simp [h, SemiabelianVariety.mapPoints_addHom, SemiabelianVariety.mapPoints_comp]
    rw [hmap]
    dsimp only [gInv]
    rw [map_add (SemiabelianVariety.mapPoints F.fst), map_add (SemiabelianVariety.mapPoints F.snd),
      F.hom_fst_inl, F.hom_fst_inr, add_zero, F.hom_snd_inl, F.hom_snd_inr, zero_add]
    exact hrecon z
  have h_inj : Function.Injective (SemiabelianVariety.mapPoints h) := hleft.injective
  have h_surj : Function.Surjective (SemiabelianVariety.mapPoints h) := hright.surjective
  refine ⟨A, C, h ≫ f, (SemiabelianVariety.isOrdinary_iff p L F A).mp hA, hC, ?_, ?_⟩
  · change Function.Surjective (SemiabelianVariety.mapPoints (h ≫ f))
    rw [SemiabelianVariety.mapPoints_comp]
    exact hf_surj.comp h_surj
  · change (SemiabelianVariety.mapPoints (h ≫ f)).ker.carrier.Finite
    have hker : (SemiabelianVariety.mapPoints (h ≫ f)).ker.carrier =
        SemiabelianVariety.mapPoints h ⁻¹' (SemiabelianVariety.mapPoints f).ker.carrier := by
      ext z
      change SemiabelianVariety.mapPoints (h ≫ f) z = 0 ↔
        SemiabelianVariety.mapPoints f (SemiabelianVariety.mapPoints h z) = 0
      rw [SemiabelianVariety.mapPoints_comp]
      rfl
    rw [hker]
    exact hf_fin.preimage h_inj.injOn


end OrdinaryML.Honest
