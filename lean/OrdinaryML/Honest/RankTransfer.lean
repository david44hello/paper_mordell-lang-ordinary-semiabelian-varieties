-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.RankCount

/-!
# Complementary ranks in a quotient (Lemma 7.1)

Apply the universal property of the abelian quotient to a surjection.
For the resulting surjection u of abelian varieties choose a polarization
projection r whose restriction to the connected kernel is an isogeny.
The combined map (u,r) is then an isogeny to a product. In particular
the rank calculation does not assume that u is separable.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Set
namespace OrdinaryML.Honest
open SemiabelianVariety

/-- The universal abelian quotient (Barsotti–Chevalley) and the standard
product and dimension formulas on abelian varieties. No condition about
p-rank along a general quotient is included. -/
structure RankInputs (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L]
    (B : GroupFacts p L) : Prop where
  abelian : ∀ G : SemiabelianVariety L,
    ∃ (A : SemiabelianVariety L) (π : Hom G A), A.IsAbelian ∧ Function.Surjective (mapPoints π) ∧
      G.abDim = A.abDim ∧ G.pRank p = A.pRank p ∧
      ∀ {V : SemiabelianVariety L} (f : Hom G V), V.IsAbelian →
        ∃ u : Hom A V, ∀ x, mapPoints u (mapPoints π x) = mapPoints f x
  product : ∀ A V : SemiabelianVariety L, A.IsAbelian → V.IsAbelian →
    (B.prod A V).IsAbelian ∧ (B.prod A V).abDim = A.abDim + V.abDim ∧
      (B.prod A V).pRank p = A.pRank p + V.pRank p
  dimension : ∀ {A V : SemiabelianVariety L} (f : Hom A V), A.IsAbelian → V.IsAbelian →
    IsIsogeny f → A.abDim = V.abDim
  /-- The order of the vector space of geometric p-torsion on an abelian
  variety, in terms of the p-rank of its abelian quotient. -/
  firstLevel : ∀ A : SemiabelianVariety L, A.IsAbelian →
    Nat.card (TorsionCount.Killed A.RationalPoints p) = p ^ A.pRank p

private theorem finite_fibre {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N)
    (h : f.ker.carrier.Finite) (b : N) : {x | f x = b}.Finite := by
  rcases ({x | f x = b} : Set M).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · rw [he]; exact Set.finite_empty
  refine (h.image (z + ·)).subset fun x hx => ⟨x - z, ?_, by abel_nf⟩
  show f (x - z) = 0
  rw [map_sub, show f x = b from hx, show f z = b from hz, sub_self]

namespace RankInputs

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] {B : GroupFacts p L}
    (D : RankInputs p L B)
include D

theorem invariants {A V : SemiabelianVariety L} (f : Hom A V) (ha : A.IsAbelian)
    (hv : V.IsAbelian) (hf : IsIsogeny f) : A.abDim = V.abDim ∧ A.pRank p = V.pRank p := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, _, _, hgs, hgk, _⟩ := B.exists_isogeny_reverse f hf.1 hf.2
  have da := fun x => B.divisible A x p hp.ne_zero
  have dv := fun x => B.divisible V x p hp.ne_zero
  have ca := D.firstLevel A ha
  have cv := D.firstLevel V hv
  exact ⟨D.dimension f ha hv hf, le_antisymm
    (TorsionCount.le hp da dv ca cv (mapPoints f) hf.1 hf.2)
    (TorsionCount.le hp dv da cv ca (mapPoints g) hgs hgk)⟩

theorem quotient {A Q : SemiabelianVariety L} (u : Hom A Q)
    (ha : A.IsAbelian) (hq : Q.IsAbelian) (hu : Function.Surjective (mapPoints u)) :
    ∃ V : SemiabelianVariety L, A.abDim = Q.abDim + V.abDim ∧
      A.pRank p = Q.pRank p + V.pRank p := by
  have hc : IsClosed ((mapPoints u).ker : Set A.RationalPoints) :=
    isClosed_singleton.preimage (continuous_mapPoints u)
  obtain ⟨H, i, c, hi, hsub, hcov⟩ := B.exists_identityComponent A _ hc
  obtain ⟨V, r, hir⟩ := B.polarization i hi ha
  have hv := B.isAbelian_of_surjective (i ≫ r : Hom H V)
    (B.subgroupFacts.subabelian i hi ha) hir.1
  obtain ⟨hprod, hdim, hrank⟩ := D.product Q V hq hv
  let f : Hom A (B.prod Q V) := addHom (u ≫ B.inl) (r ≫ B.inr)
  have hf (x : A.RationalPoints) : mapPoints f x =
      mapPoints B.inl (mapPoints u x) + mapPoints B.inr (mapPoints r x) := by
    simp [f, mapPoints_addHom, mapPoints_comp]
  have e (z : H.RationalPoints) : mapPoints (i ≫ r : Hom H V) z = mapPoints r (mapPoints i z) := by
    rw [mapPoints_comp]; rfl
  have hf_surj : Function.Surjective (mapPoints f) := by
    intro y
    obtain ⟨x, hx⟩ := hu (mapPoints B.fst y)
    obtain ⟨z, hz⟩ := hir.1 (mapPoints B.snd y - mapPoints r x)
    have hz₀ : mapPoints u (mapPoints i z) = 0 := hsub ⟨z, rfl⟩
    rw [e] at hz
    refine ⟨x + mapPoints i z, ?_⟩
    rw [hf, map_add (mapPoints u), map_add (mapPoints r), hz₀, add_zero, hx, hz,
      add_sub_cancel, B.hom_inl_add_inr]
  have hf_fin : (mapPoints f).ker.carrier.Finite := by
    let fibre (b : A.RationalPoints) :=
      {z : H.RationalPoints | mapPoints (i ≫ r : Hom H V) z = -mapPoints r b}
    have fin (b : A.RationalPoints) : (fibre b).Finite := finite_fibre _ hir.2 _
    refine (c.finite_toSet.biUnion (fun b _ => (fin b).image (fun z => b + mapPoints i z))).subset ?_
    intro x hx
    change mapPoints f x = 0 at hx
    have hx₁ := congrArg (mapPoints B.fst) hx
    have hx₂ := congrArg (mapPoints B.snd) hx
    rw [hf, map_add, B.hom_fst_inl, B.hom_fst_inr, map_zero, add_zero] at hx₁
    rw [hf, map_add, B.hom_snd_inl, B.hom_snd_inr, map_zero, zero_add] at hx₂
    obtain ⟨b, hb, _, ⟨z, rfl⟩, rfl⟩ := Set.mem_iUnion₂.mp (hcov hx₁)
    refine Set.mem_iUnion₂.mpr ⟨b, hb, z, ?_, rfl⟩
    change mapPoints (i ≫ r : Hom H V) z = -mapPoints r b
    rw [e]
    rw [map_add] at hx₂
    exact eq_neg_of_add_eq_zero_right hx₂
  obtain ⟨hd, hp⟩ := D.invariants f ha hprod ⟨hf_surj, hf_fin⟩
  exact ⟨V, hd.trans hdim, hp.trans hrank⟩

theorem ranks {G Q : SemiabelianVariety L} (f : Hom G Q)
    (hf : Function.Surjective (mapPoints f)) :
    ∃ r d : ℕ, G.pRank p = Q.pRank p + r ∧ G.abDim = Q.abDim + d ∧ r ≤ d := by
  obtain ⟨A, π, ha, _, hda, hra, univ⟩ := D.abelian G
  obtain ⟨V, ρ, hv, hρ, hdv, hrv, _⟩ := D.abelian Q
  obtain ⟨u, hu⟩ := univ (f ≫ ρ : Hom G V) hv
  have h : Function.Surjective (mapPoints u) := by
    intro y
    obtain ⟨x, rfl⟩ := hρ y
    obtain ⟨z, rfl⟩ := hf x
    exact ⟨mapPoints π z, by rw [hu, mapPoints_comp]; rfl⟩
  obtain ⟨N, hd, hr⟩ := D.quotient u ha hv h
  exact ⟨N.pRank p, N.abDim, by rw [hra, hrv, hr], by rw [hda, hdv, hd], B.pRank_le_abDim N⟩

end RankInputs
end OrdinaryML.Honest
