-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import Mathlib.Algebra.Module.Projective

/-!
# Complements by restriction of characters and polarizations

If a map out of G restricts to an isogeny on U, the reduced connected
kernel is a complement. This handles both kinds of factor in Lemma 7.1.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry Set
namespace OrdinaryML.Honest
open SemiabelianVariety

/-- A subgroup containing a divisible summand up to finite index suffices
for the covering argument. Finite quotients of a divisible group vanish. -/
private theorem sum_cover {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (div : ∀ x : M, ∀ n : ℕ, n ≠ 0 → ∃ y, n • y = x)
    (i : N →+ M) (j : P →+ M) (c : Finset M)
    (h : ∀ x : M, ∃ a ∈ c, ∃ u v, x = a + (i u + j v)) :
    ∀ x : M, ∃ u v, x = i u + j v := by
  let S := i.range ⊔ j.range
  let q := QuotientAddGroup.mk' S
  have hf : (Set.univ : Set (M ⧸ S)).Finite := by
    refine (c.finite_toSet.image q).subset ?_
    intro z _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective S z
    obtain ⟨a, ha, u, v, rfl⟩ := h x
    have hz : i u + j v ∈ S :=
      AddSubgroup.mem_sup.mpr ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    have he : q (i u + j v) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hz
    exact ⟨a, ha, by rw [map_add, he, add_zero]⟩
  have : Finite (M ⧸ S) := Set.finite_univ_iff.mp hf
  intro x
  obtain ⟨y, hy⟩ := div x (Nat.card (M ⧸ S)) Nat.card_pos.ne'
  have hx : x ∈ S := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q x = 0
    rw [← hy, map_nsmul, card_nsmul_eq_zero']
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩ := AddSubgroup.mem_sup.mp hx
  exact ⟨u, v, huv.symm⟩

namespace GroupFacts

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] (B : GroupFacts p L)
include B

theorem complement_of_restriction {U G V : SemiabelianVariety L} (i : Hom U G) (r : Hom G V)
    (h : IsIsogeny (G := U) (H := V) (i ≫ r)) :
    ∃ (H : SemiabelianVariety L) (j : Hom H G), IsClosedImmersion j.hom.hom.left ∧
      (∀ x, ∃ u v, x = mapPoints i u + mapPoints j v) ∧
      (Set.range (mapPoints i) ∩ Set.range (mapPoints j)).Finite := by
  have hc : IsClosed ((mapPoints r).ker : Set G.RationalPoints) :=
    isClosed_singleton.preimage (continuous_mapPoints r)
  obtain ⟨H, j, c, hj, hsub, hcov⟩ := B.exists_identityComponent G _ hc
  have apply_comp (x : U.RationalPoints) :
      mapPoints (i ≫ r : Hom U V) x = mapPoints r (mapPoints i x) := by
    rw [mapPoints_comp]; rfl
  refine ⟨H, j, hj, sum_cover (B.divisible G) (mapPoints i) (mapPoints j) c ?_, ?_⟩
  · intro x
    obtain ⟨u, hu⟩ := h.1 (mapPoints r x)
    have hx : x - mapPoints i u ∈ (mapPoints r).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ← apply_comp, hu, sub_self]
    obtain ⟨a, ha, _, ⟨v, rfl⟩, e⟩ := Set.mem_iUnion₂.mp (hcov hx)
    refine ⟨a, ha, u, v, ?_⟩
    have e' : a + mapPoints j v = x - mapPoints i u := e
    rw [← sub_add_cancel x (mapPoints i u), ← e']
    abel
  · refine (h.2.image (mapPoints i)).subset ?_
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    refine ⟨x, ?_, rfl⟩
    change mapPoints (i ≫ r : Hom U V) x = 0
    rw [apply_comp]
    exact hsub hx

theorem exists_abelian_complement (A : SemiabelianVariety L) (ha : A.IsAbelian)
    {U : SemiabelianVariety L} (i : Hom U A) (hi : IsClosedImmersion i.hom.hom.left) :
    ∃ (V : SemiabelianVariety L) (j : Hom V A), IsClosedImmersion j.hom.hom.left ∧ V.IsAbelian ∧
      (∀ x, ∃ u v, x = mapPoints i u + mapPoints j v) ∧
      (Set.range (mapPoints i) ∩ Set.range (mapPoints j)).Finite := by
  obtain ⟨D, r, hr⟩ := B.polarization i hi ha
  obtain ⟨V, j, hj, hcov, hfin⟩ := B.complement_of_restriction i r hr
  exact ⟨V, j, hj, B.subgroupFacts.subabelian j hj ha, hcov, hfin⟩

theorem exists_torus_complement (T : SemiabelianVariety L) (ht : GroupScheme.IsTorus T.toGroupScheme)
    {U : SemiabelianVariety L} (i : Hom U T) (hi : IsClosedImmersion i.hom.hom.left) :
    ∃ (V : SemiabelianVariety L) (j : Hom V T), IsClosedImmersion j.hom.hom.left ∧
      GroupScheme.IsTorus V.toGroupScheme ∧ (∀ x, ∃ u v, x = mapPoints i u + mapPoints j v) ∧
      (Set.range (mapPoints i) ∩ Set.range (mapPoints j)).Finite := by
  let X := B.characters
  have hu := B.subgroupFacts.subtorus i hi ht
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (X.pull i) LinearMap.id (X.restriction i ht hi)
  obtain ⟨r, hr⟩ := (X.duality ht hu).surjective s
  have e : i ≫ r = 𝟙 U.toGroupScheme := by
    apply (X.duality hu hu).injective
    rw [X.comp, hr, hs, X.id]
  have he : IsIsogeny (G := U) (H := U) (i ≫ r) := by
    unfold IsIsogeny
    rw [e, mapPoints_id]
    exact ⟨fun x => ⟨x, rfl⟩, (Set.finite_singleton (0 : U.RationalPoints)).subset
      (fun _ hx => hx)⟩
  obtain ⟨V, j, hj, hcov, hfin⟩ := B.complement_of_restriction i r he
  exact ⟨V, j, hj, B.subgroupFacts.subtorus j hj ht, hcov, hfin⟩

end GroupFacts
end OrdinaryML.Honest
