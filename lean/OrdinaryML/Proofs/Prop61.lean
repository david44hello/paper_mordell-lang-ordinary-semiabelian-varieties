-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Proofs.LocalModuleFromPoints
public import OrdinaryML.Proofs.GoodPoly
public import OrdinaryML.Proofs.Derived

/-! # Proposition 6.1. Points over a perfect closure

The isogeny goes from the given group to the product. After local
embedding, choose a dense fibre of reduction. Translate within that
fibre to obtain a dense trace on a module of formal points.
-/

open Polynomial Set

namespace OrdinaryML

section Rank

variable {D E : Type} [AddCommGroup D] [AddCommGroup E]

public theorem finiteRank_image {Γ : AddSubgroup D} (h : FiniteRank Γ) (f : D →+ E) :
    FiniteRank (Γ.map f) := by
  let g : Γ →+ Γ.map f :=
    { toFun := fun x => ⟨f x, x, x.2, rfl⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y => Subtype.ext (map_add f (x : D) y) }
  have hg : Function.Surjective g := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  rw [finiteRank_iff_rank] at h ⊢
  exact (LinearMap.rank_le_of_surjective g.toIntLinearMap hg).trans_lt h

public theorem finiteRank_preimage {Γ : AddSubgroup E} (h : FiniteRank Γ)
    (f : D →+ E) (hf : Function.Injective f) : FiniteRank (Γ.comap f) := by
  let g : Γ.comap f →+ Γ :=
    { toFun := fun x => ⟨f x, x.2⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y => Subtype.ext (map_add f (x : D) y) }
  have hg : Function.Injective g := fun x y hxy =>
    Subtype.ext (hf (congrArg (fun z : Γ => (z : E)) hxy))
  rw [finiteRank_iff_rank] at h ⊢
  exact (LinearMap.rank_le_of_injective g.toIntLinearMap hg).trans_lt h

private theorem finite_generators {Γ : AddSubgroup D} (h : FiniteRank Γ) :
    ∃ S : Finset D, ∀ x ∈ Γ, ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ AddSubgroup.closure (S : Set D) := by
  obtain ⟨B, hB, hm⟩ := (sec1_finiteRank_iff_proof Γ).mp h
  obtain ⟨s, hs, hf⟩ := (AddSubgroup.fg_iff B).mp hB
  obtain ⟨S, rfl⟩ := hf.exists_finset_coe
  exact ⟨S, hs.symm ▸ hm⟩

end Rank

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

private theorem special_from_reduction {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k]
    (W : SAWorld p L) (hW : W.Cited) (G : W.Obj) (Λ : LocalModel p k (W.Pt G))
    (hP : ∃ P : ℤ[X], IsGoodPoly P ∧ aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0)
    (htf : ∀ x : Λ.FP, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0)
    (I : AddSubgroup (W.Pt G)) {R : Type} [AddCommGroup R] [Finite R] (red : I →+ R)
    (hr : ∀ y : I, red y = 0 ↔ (y : W.Pt G) ∈ Set.range Λ.emb)
    (Γ : AddSubgroup (W.Pt G)) (hΓ : FiniteRank Γ) (hi : Γ ≤ I)
    (X : Set (W.Pt G)) (hX : IsClosed X) (hXi : IsIrreducible X)
    (hd : X ⊆ closure (X ∩ Γ)) : W.IsSpecial X := by
  obtain ⟨s, hs⟩ := finite_generators (finiteRank_preimage hΓ Λ.emb Λ.emb_injective)
  obtain ⟨M, hMR, hfg, hFM, hMc, hV⟩ := local_module_from_points_proof Λ hP htf s
  let T (r : R) := {x | x ∈ X ∧ x ∈ Γ ∧ ∃ h : x ∈ I, red ⟨x, h⟩ = r}
  have hu : X ∩ Γ ⊆ ⋃ r ∈ univ, T r := by
    rintro x ⟨hx, hΓx⟩
    exact mem_iUnion₂.mpr ⟨_, trivial, hx, hΓx, hi hΓx, rfl⟩
  obtain ⟨r, _, hd'⟩ := dense_piece hXi T finite_univ (hd.trans (closure_mono hu))
  have hn : (T r).Nonempty := by
    by_contra! he
    obtain ⟨x, hx⟩ := hXi.nonempty
    simpa [he] using hd' hx
  obtain ⟨z, _, hz, hzi, hzr⟩ := hn
  let Y := (-z + ·) '' X
  have hy : IsClosed Y := by
    have he : Y = (z + ·) ⁻¹' X := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        change z + (-z + w) ∈ X
        rwa [add_neg_cancel_left]
      · intro hx
        exact ⟨z+x, hx, neg_add_cancel_left _ _⟩
    rw [he]
    exact hX.preimage (W.continuous_add_left G _)
  have hyi : IsIrreducible Y := hXi.image _ (W.continuous_add_left G (-z)).continuousOn
  have hdY : Y ⊆ closure (Y ∩ Λ.emb '' Λ.V M) := by
    refine (image_mono hd').trans ((image_closure_subset_closure_image
      (W.continuous_add_left G (-z))).trans (closure_mono ?_))
    rintro _ ⟨x, ⟨hx, hxΓ, hxi, hxr⟩, rfl⟩
    let y : I := - (⟨z, hzi⟩ : I) + ⟨x, hxi⟩
    have hr0 : red y = 0 := by
      unfold y
      rw [map_add, map_neg, hzr, hxr, neg_add_cancel]
    obtain ⟨v, hv⟩ := (hr y).mp hr0
    have hmem : v ∈ Γ.comap Λ.emb := by
      rw [AddSubgroup.mem_comap, hv]
      exact Γ.add_mem (Γ.neg_mem hz) hxΓ
    exact ⟨⟨x, hx, rfl⟩, v, hV _ (hs _ hmem), hv⟩
  have hsy := lemma_5_2_proof W hW G Λ hP M hMR hfg hFM hMc Y hy hyi hdY
  have hh : (z + ·) '' Y = X := by
    unfold Y
    rw [image_image]
    simp only [add_neg_cancel_left, image_id']
  exact hh ▸ special_translate W z hsy

/-- General Proposition 6.1 given any local-embedding provider (either abstract `SAWorld.CitedLocal`
or the concrete `HonestCitedLocal` built from `ConstantFormalChart.toLocalModel`). -/
public theorem prop_6_1_of_embedding.{u} (W : SAWorld.{u} p L) (hW : W.Cited) (Ar : W.Arith)
    (hemb : ∀ K, SubfieldFG K → (K : Set L).Infinite → ∀ (A C : W.Obj), W.IsOrdinary A →
      W.IsConstant C → Ar.DefOver K (W.prod A C) →
      ∀ S : Finset (Ar.Rat (perfSub K) (W.prod A C)),
      ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : CharP k p) (_ : TopologicalSpace k)
        (_ : DiscreteTopology k) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharP Ω p)
        (W' : SAWorld.{u} p Ω) (G' : W'.Obj) (Λ : LocalModel p k (W'.Pt G'))
        (ψ : Ar.Rat (perfSub K) (W.prod A C) →+ W'.Pt G') (Int : AddSubgroup (W'.Pt G'))
        (R : Type) (_ : AddCommGroup R) (_ : Finite R) (red : Int →+ R)
        (bc : Set (W.Pt (W.prod A C)) → Set (W'.Pt G')),
        W'.Cited ∧
        (∃ P : ℤ[X], P.Monic ∧
          (∀ ζ : ℂ, aeval ζ P = 0 → ‖ζ‖ = (Fintype.card k : ℝ) ∨ ‖ζ‖ ^ 2 = (Fintype.card k : ℝ)) ∧
          aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0) ∧
        (∀ x : Λ.FP, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0) ∧
        Function.Injective ψ ∧ (∀ s ∈ S, ψ s ∈ Int) ∧
        (∀ x n, n ≠ (0 : ℤ) → ψ (n • x) ∈ Int → ψ x ∈ Int) ∧
        (∀ y : Int, red y = 0 ↔ (y : W'.Pt G') ∈ Set.range Λ.emb) ∧
        ∀ X ∈ Ar.ClosedOver K (W.prod A C), IsClosed (bc X) ∧
          (IsIrreducible X → IsIrreducible (bc X)) ∧
          (∀ x, ψ x ∈ bc X ↔ (x : W.Pt (W.prod A C)) ∈ X) ∧
          (∀ T : Set (Ar.Rat (perfSub K) (W.prod A C)), Subtype.val '' T ⊆ X →
            X ⊆ closure (Subtype.val '' T) → bc X ⊆ closure (ψ '' T)) ∧
          (IsIrreducible X → W'.IsZSpecial (bc X) → W.IsZSpecial X))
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
  obtain ⟨s, hs⟩ := finite_generators hD
  obtain ⟨k, fk, fin, cp, tk, dk, Ω, fΩ, alg, cpΩ, W', G', Λ, ψ, I, R, ag, fr, red, bc,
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
  have hs' := special_from_reduction W' hW' G' Λ hp' ht I red hr (D.map ψ)
    (finiteRank_image hD ψ) hI (bc (closure (W.hom f '' X))) hclosed' hirr hd''
  exact (hW.zSpecial_iff_special _ _ hclosed hi).mp (hdesc hi
    ((hW'.zSpecial_iff_special _ _ hclosed' hirr).mpr hs'))

public theorem prop_6_1_proof (W : SAWorld p L) (hW : W.Cited) (Ar : W.Arith)
    (hloc : W.CitedLocal Ar) (G : W.Obj) (hG : W.InClass G) (K₀ : Subfield L)
    (hK₀ : SubfieldFG K₀) (hGK : Ar.DefOver K₀ G) (Γ : AddSubgroup (W.Pt G)) (hΓ : FiniteRank Γ)
    (hΓK : Γ ≤ Ar.Rat (perfSub K₀) G) (X : Set (W.Pt G)) (hX : X ∈ Ar.ClosedOver K₀ G)
    (hXi : IsIrreducible X) (hd : X ⊆ closure (X ∩ Γ)) : W.IsSpecial X :=
  prop_6_1_of_embedding W hW Ar hloc.local_embedding G hG K₀ hK₀ hGK Γ hΓ hΓK X hX hXi hd

end OrdinaryML
