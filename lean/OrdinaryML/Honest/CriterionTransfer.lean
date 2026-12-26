-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import OrdinaryML.Honest.InvariantLocal

/-! # Reduction to a single group with the invariant-set criterion -/
open Polynomial Set
namespace OrdinaryML
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]

include p in
omit [IsAlgClosed L] in
private theorem perf_mono {K K' : Subfield L} (h : K ≤ K') : perfSub K ≤ perfSub K' := by
  intro x hx
  change x ∈ perfectClosure K L at hx
  change x ∈ perfectClosure K' L
  rw [mem_perfectClosure_iff, ringExpChar.eq K p] at hx
  rw [mem_perfectClosure_iff, ringExpChar.eq K' p]
  obtain ⟨n, y, hy⟩ := hx
  exact ⟨n, ⟨y, h y.2⟩, hy⟩


public theorem prop_6_1_via_criterion.{u} (W : SAWorld.{u} p L) (hW : W.Cited) (Ar : W.Arith)
    (hemb : ∀ K, SubfieldFG K → (K : Set L).Infinite → ∀ (A C : W.Obj), W.IsOrdinary A →
      W.IsConstant C → Ar.DefOver K (W.prod A C) →
      ∀ S : Finset (Ar.Rat (perfSub K) (W.prod A C)),
      ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : CharP k p) (_ : TopologicalSpace k)
        (_ : DiscreteTopology k) (E : Type) (_ : AddCommGroup E) (_ : TopologicalSpace E)
        (special : Set E → Prop) (Λ : LocalModel p k E)
        (ψ : Ar.Rat (perfSub K) (W.prod A C) →+ E) (Int : AddSubgroup E)
        (R : Type) (_ : AddCommGroup R) (_ : Finite R) (red : Int →+ R)
        (bc : Set (W.Pt (W.prod A C)) → Set E),
        Honest.InvariantCriterion E special ∧
        (∃ P : ℤ[X], P.Monic ∧
          (∀ ζ : ℂ, aeval ζ P = 0 → ‖ζ‖ = (Fintype.card k : ℝ) ∨ ‖ζ‖ ^ 2 = (Fintype.card k : ℝ)) ∧
          aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0) ∧
        (∀ x : Λ.FP, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0) ∧
        Function.Injective ψ ∧ (∀ s ∈ S, ψ s ∈ Int) ∧
        (∀ x n, n ≠ (0 : ℤ) → ψ (n • x) ∈ Int → ψ x ∈ Int) ∧
        (∀ y : Int, red y = 0 ↔ (y : E) ∈ Set.range Λ.emb) ∧
        ∀ X ∈ Ar.ClosedOver K (W.prod A C), IsClosed (bc X) ∧
          (IsIrreducible X → IsIrreducible (bc X)) ∧
          (∀ x, ψ x ∈ bc X ↔ (x : W.Pt (W.prod A C)) ∈ X) ∧
          (∀ T : Set (Ar.Rat (perfSub K) (W.prod A C)), Subtype.val '' T ⊆ X →
            X ⊆ closure (Subtype.val '' T) → bc X ⊆ closure (ψ '' T)) ∧
          (IsIrreducible X → special (bc X) → W.IsZSpecial X))
    (G : W.Obj) (hG : W.InClass G) (K₀ : Subfield L)
    (hK₀ : SubfieldFG K₀) (hGK : Ar.DefOver K₀ G) (Γ : AddSubgroup (W.Pt G)) (hΓ : FiniteRank Γ)
    (hΓK : Γ ≤ Ar.Rat (perfSub K₀) G) (X : Set (W.Pt G)) (hX : X ∈ Ar.ClosedOver K₀ G)
    (hXi : IsIrreducible X) (hd : X ⊆ closure (X ∩ Γ)) : W.IsSpecial X := by
  obtain ⟨K, A, C, f, hle, hK, hf, ho, hc, hprod, hrat, hcl⟩ :=
    Ar.exists_isogeny_to_product G K₀ hK₀ hGK hG
  have hΓK' : Γ ≤ Ar.Rat (perfSub K) G :=
    hΓK.trans (Ar.rat_mono _ _ G (perf_mono (p := p) hle))
  have him : Γ.map (W.hom f) ≤ Ar.Rat (perfSub K) (W.prod A C) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hrat _ (hΓK' hx)
  have hcont := W.continuous_hom f
  have hi := (hXi.image (W.hom f) hcont.continuousOn).closure
  have hcX := hcl X (Ar.closedOver_mono _ _ G X hle hX)
  have hd' : closure (W.hom f '' X) ⊆ closure (closure (W.hom f '' X) ∩ Γ.map (W.hom f)) := by
    apply closure_minimal _ isClosed_closure
    refine (image_mono hd).trans ((image_closure_subset_closure_image hcont).trans
      (closure_mono ?_))
    rintro _ ⟨x, ⟨hx, hxΓ⟩, rfl⟩
    exact ⟨subset_closure (mem_image_of_mem (W.hom f) hx), x, hxΓ, rfl⟩
  apply hW.special_of_closure_image G _ f X (Ar.isClosed_of_closedOver K₀ G X hX) hXi hf.2
  have hclosed := Ar.isClosed_of_closedOver K _ _ hcX
  by_cases hfin : (K : Set L).Finite
  · apply (hW.special_iff_denseTorsion _ _ hclosed hi).mpr
    refine ⟨0, ?_⟩
    simp only [zero_add, image_id']
    refine hd'.trans (closure_mono ?_)
    exact fun x hx => ⟨hx.1, Ar.isOfFinAddOrder_of_finite K _ hprod hfin x (him hx.2)⟩
  let B := Ar.Rat (perfSub K) (W.prod A C)
  let D := (Γ.map (W.hom f)).comap B.subtype
  have hD : FiniteRank D := finiteRank_preimage (finiteRank_image hΓ _) B.subtype B.subtype_injective
  obtain ⟨s, hs⟩ := Honest.generators_in_subgroup hD
  obtain ⟨k, fk, fin, cp, tk, dk, E, gE, tE, special, Λ, ψ, I, R, ag, fr, red, bc,
    hW', hp, ht, _, hsi, hdiv, hr, hbc⟩ := hemb K hK hfin A C ho hc hprod s
  have hI : D.map ψ ≤ I := by
    have hle' : AddSubgroup.closure (s : Set B) ≤ I.comap ψ :=
      (AddSubgroup.closure_le _).mpr hsi
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm, hmx⟩ := hs x hx
    exact hdiv x m hm (hle' hmx)
  obtain ⟨hclosed', hi', hmem, hdens, hdesc⟩ := hbc _ hcX
  have hirr := hi' hi
  let T := {x : B | (x : W.Pt (W.prod A C)) ∈ closure (W.hom f '' X) ∧ x ∈ D}
  have hsub : Subtype.val '' T ⊆ closure (W.hom f '' X) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  have hdT : closure (W.hom f '' X) ⊆ closure (Subtype.val '' T) := by
    refine hd'.trans (closure_mono ?_)
    rintro x ⟨hx, hxΓ⟩
    exact ⟨⟨x, him hxΓ⟩, ⟨hx, hxΓ⟩, rfl⟩
  have hd'' : bc (closure (W.hom f '' X)) ⊆ closure (bc (closure (W.hom f '' X)) ∩ D.map ψ) := by
    refine (hdens T hsub hdT).trans (closure_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hmem x).mpr hx.1, x, hx.2, rfl⟩
  have hp' : ∃ P : ℤ[X], IsGoodPoly P ∧
      aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0 := by
    obtain ⟨P, hPm, hPr, hPa⟩ := hp
    exact ⟨P, isGoodPoly_of_roots P (Fintype.card k) Fintype.one_lt_card hPm hPr, hPa⟩
  have hs' := Honest.InvariantCriterion.fromReduction hW' Λ hp' ht I red hr (D.map ψ)
    (finiteRank_image hD ψ) hI (bc (closure (W.hom f '' X))) hclosed' hirr hd''
  exact (hW.zSpecial_iff_special _ _ hclosed hi).mp (hdesc hi hs')


end OrdinaryML
