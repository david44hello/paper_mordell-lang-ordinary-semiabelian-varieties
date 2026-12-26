-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts

/-!
# Subgroups of a product of a torus and an abelian variety (Lemma 7.1)

For a closed semiabelian subgroup S of a torus T times an abelian variety A put K = { t | (t,0) ∈ S }. The map S → T/K
kills the kernel on points of S → pr₂(S). The quotient by this reduced
kernel is isogenous to pr₂(S), so is abelian even in the inseparable case.
Its image in T/K is both abelian and toric and must vanish.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
namespace OrdinaryML.Honest
open SemiabelianVariety

variable {L : Type} [Field L] [IsAlgClosed L]

variable {p : ℕ} [Fact p.Prime]

theorem SubgroupInputs.abelian_to_torus (D : SubgroupInputs L) (B : GroupFacts p L)
    {A T : SemiabelianVariety L} (hA : A.IsAbelian) (hT : GroupScheme.IsTorus T.toGroupScheme)
    (f : Hom A T) (a : RationalPoints A) : mapPoints f a = 0 := by
  obtain ⟨U, s, i, hi, hs, he⟩ := B.exists_image f
  have hu := B.finite_inter_torus_abelian i i hi hi (D.subtorus i hi hT)
    (B.isAbelian_of_surjective s hA hs)
  rw [Set.inter_self] at hu
  have : Finite (Set.range (mapPoints i)) := hu.to_subtype
  have : Finite (RationalPoints U) :=
    Finite.of_injective (Set.rangeFactorization (mapPoints i))
      (Set.rangeFactorization_injective.mpr (injective_of_isClosedImmersion i hi))
  obtain ⟨b, hb⟩ := B.divisible U (mapPoints s a) (Nat.card (RationalPoints U))
    Nat.card_pos.ne'
  rw [← he, ← hb, card_nsmul_eq_zero', map_zero]

/-- Passing through the quotient by the reduced kernel, rather than identifying
a bijective isogeny with an isomorphism. -/
theorem SubgroupInputs.vanish (D : SubgroupInputs L) (B : GroupFacts p L)
    {S A T : SemiabelianVariety L} (a : Hom S A) (t : Hom S T)
    (hA : A.IsAbelian) (hT : GroupScheme.IsTorus T.toGroupScheme)
    (h : (mapPoints a).ker ≤ (mapPoints t).ker) (s : RationalPoints S) :
    mapPoints t s = 0 := by
  have hc : IsClosed ((mapPoints a).ker : Set (RationalPoints S)) :=
    isClosed_singleton.preimage (continuous_mapPoints a)
  obtain ⟨Q, q, hq, eq, hfac⟩ := B.exists_quotient S _ hc
  obtain ⟨g, hg⟩ := hfac A a le_rfl
  obtain ⟨u, hu⟩ := hfac T t h
  obtain ⟨V, v, i, hi, hv, e⟩ := B.exists_image g
  have hfin : (mapPoints v).ker.carrier.Finite := by
    apply (Set.finite_singleton (0 : RationalPoints Q)).subset
    intro x hx
    obtain ⟨y, rfl⟩ := hq x
    change mapPoints v (mapPoints q y) = 0 at hx
    show mapPoints q y = 0
    rw [← AddMonoidHom.mem_ker, eq, AddMonoidHom.mem_ker, ← hg, ← e, hx, map_zero]
  obtain ⟨w, _, _, hw, _, _⟩ := B.exists_isogeny_reverse v hv hfin
  have hQ := B.isAbelian_of_surjective w (D.subabelian i hi hA) hw
  rw [← hu, D.abelian_to_torus B hQ hT]

theorem SubgroupInputs.split (D : SubgroupInputs L) (B : GroupFacts p L)
    (T A : SemiabelianVariety L) (hT : GroupScheme.IsTorus T.toGroupScheme) (hA : A.IsAbelian)
    {S : SemiabelianVariety L} (j : Hom S (B.prod T A)) (hj : IsClosedImmersion j.hom.hom.left) :
    ∃ (T₁ A₁ : SemiabelianVariety L) (i₁ : Hom T₁ T) (j₁ : Hom A₁ A),
      IsClosedImmersion i₁.hom.hom.left ∧ IsClosedImmersion j₁.hom.hom.left ∧
      GroupScheme.IsTorus T₁.toGroupScheme ∧ A₁.IsAbelian ∧
      Set.range (mapPoints j) =
        {z | mapPoints B.fst z ∈ Set.range (mapPoints i₁) ∧
             mapPoints B.snd z ∈ Set.range (mapPoints j₁)} := by
  let K := (mapPoints j).range.comap (mapPoints (B.inl (A := T) (B := A)))
  have hK : IsClosed (K : Set (RationalPoints T)) :=
    (isClosedEmbedding_of_isClosedImmersion j hj).isClosed_range.preimage
      (continuous_mapPoints B.inl)
  obtain ⟨Q, q, hq, eq, _⟩ := B.exists_quotient T K hK
  let t : Hom S T := j ≫ B.fst
  let a : Hom S A := j ≫ B.snd
  have ht (s : RationalPoints S) : mapPoints t s = mapPoints B.fst (mapPoints j s) := by
    rw [show t = j ≫ B.fst from rfl, mapPoints_comp]; rfl
  have ha (s : RationalPoints S) : mapPoints a s = mapPoints B.snd (mapPoints j s) := by
    rw [show a = j ≫ B.snd from rfl, mapPoints_comp]; rfl
  have hker : (mapPoints a).ker ≤ (mapPoints (t ≫ q)).ker := by
    intro s hs
    rw [AddMonoidHom.mem_ker, ha] at hs
    rw [mapPoints_comp, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, ← AddMonoidHom.mem_ker, eq]
    have e := B.hom_inl_add_inr (mapPoints j s)
    rw [hs, map_zero, add_zero] at e
    exact ⟨s, by rw [ht]; exact e.symm⟩
  have left (s : RationalPoints S) : mapPoints (B.inl (B := A)) (mapPoints t s) ∈ (mapPoints j).range := by
    have h := D.vanish B a (t ≫ q) hA (D.quotientTorus q hq hT) hker s
    rw [mapPoints_comp, AddMonoidHom.comp_apply, ← AddMonoidHom.mem_ker, eq] at h
    exact h
  have right (s : RationalPoints S) : mapPoints (B.inr (A := T)) (mapPoints a s) ∈ (mapPoints j).range := by
    have e := B.hom_inl_add_inr (mapPoints j s)
    rw [← ht, ← ha] at e
    rw [show mapPoints (B.inr (A := T)) (mapPoints a s) = mapPoints j s - mapPoints B.inl (mapPoints t s) from eq_sub_iff_add_eq'.mpr e]
    exact (mapPoints j).range.sub_mem ⟨s, rfl⟩ (left s)
  obtain ⟨U, u, i, hi, hu, eu⟩ := B.exists_image t
  obtain ⟨V, v, l, hl, hv, ev⟩ := B.exists_image a
  refine ⟨U, V, i, l, hi, hl, D.subtorus i hi hT, D.subabelian l hl hA, ?_⟩
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨⟨_, (eu s).trans (ht s)⟩, ⟨_, (ev s).trans (ha s)⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨r, rfl⟩ := hu x
    obtain ⟨s, rfl⟩ := hv y
    rw [eu] at hx
    rw [ev] at hy
    have h := (mapPoints j).range.add_mem (left r) (right s)
    rw [hx, hy, B.hom_inl_add_inr] at h
    exact h

end OrdinaryML.Honest
