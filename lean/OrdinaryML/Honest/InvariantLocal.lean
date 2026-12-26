-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Proofs.Prop61

/-! # The local reduction needs an invariant-set criterion, not a global category -/

open Polynomial Set
open scoped PowerSeries.WithPiTopology
namespace OrdinaryML.Honest


private theorem transfer_annihilator {D B : Type*} [AddCommGroup D] [AddCommGroup B]
    (e : D ≃+ B) (F : AddMonoid.End D) (G : AddMonoid.End B) (he : ∀ x, G (e x) = e (F x))
    (P : ℤ[X]) (hp : aeval F P = 0) : aeval G P = 0 := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hi (i : ℕ) : (⇑G)^[i] (e x) = e ((⇑F)^[i] x) := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply', ih, he]
  have h := congrArg (fun f : AddMonoid.End D => e (f x)) hp
  change e (aeval F P x) = e 0 at h
  change aeval G P (e x) = 0
  simpa only [aeval_add_end_apply, map_zero, map_sum, map_zsmul, hi] using h


public theorem generators_in_subgroup {D : Type} [AddCommGroup D] {Γ : AddSubgroup D} (h : FiniteRank Γ) :
    ∃ S : Finset D, ∀ x ∈ Γ, ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ AddSubgroup.closure (S : Set D) := by
  obtain ⟨B, hB, hm⟩ := (sec1_finiteRank_iff_proof Γ).mp h
  obtain ⟨s, hs, hf⟩ := (AddSubgroup.fg_iff B).mp hB
  obtain ⟨S, rfl⟩ := hf.exists_finset_coe
  exact ⟨S, hs.symm ▸ hm⟩

variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [TopologicalSpace E]

/-- Only the local group, translation and the criterion of [Z, Theorem 3.10]
are used to pass from a dense formal piece to specialness. -/
public structure InvariantCriterion (E : Type) [AddCommGroup E] [TopologicalSpace E]
    (special : Set E → Prop) : Prop where
  translation : ∀ a : E, Continuous (a + ·)
  translate : ∀ a {X}, special X → special ((a + ·) '' X)
  invariant : ∀ (S : AddSubgroup E) (F : S →+ S) (P : ℤ[X]),
    IsGoodPoly P → aeval (show AddMonoid.End S from F) P = 0 → ∀ X : Set E, IsClosed X →
      IsIrreducible X → ∀ T : Set S, Subtype.val '' T ⊆ X → X ⊆ closure (Subtype.val '' T) →
        F '' T ⊆ T → special X

variable {special : Set E → Prop} (D₀ : InvariantCriterion E special)
include D₀

private theorem local_piece {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k]
    (Λ : LocalModel p k E)
    (hP : ∃ P : ℤ[X], IsGoodPoly P ∧ aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0)
    (M : Submodule ℤ_[p] Λ.FP) (hMR : M ≤ Λ.PR) (hMfg : M.FG)
    (hFM : ∀ x ∈ M, Λ.frob x ∈ M) (hMc : IsCompact (Λ.coord '' (M : Set Λ.FP)))
    (X : Set E) (hX : IsClosed X) (hXi : IsIrreducible X)
    (hd : X ⊆ closure (X ∩ Λ.emb '' Λ.V M)) : special X := by
  obtain ⟨A, ha, _, T, hT, hcover⟩ := theorem_B_proof Λ M hMR hMfg hFM hMc X hX
  let D (a : Λ.FP) := (Λ.emb a + ·) '' (Λ.emb '' T a)
  have hU : X ∩ Λ.emb '' Λ.V M = ⋃ a ∈ A, D a := by
    have he : X ∩ Λ.emb '' Λ.V M = Λ.emb '' {x | x ∈ Λ.V M ∧ Λ.emb x ∈ X} := by
      ext x
      constructor
      · rintro ⟨hx, v, hv, rfl⟩
        exact ⟨v, ⟨hv, hx⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hx⟩, rfl⟩
        exact ⟨hx, v, hv, rfl⟩
    rw [he, hcover]
    simp only [D, image_iUnion, image_image, map_add]
  rw [hU] at hd
  obtain ⟨a, ha', hd'⟩ := dense_piece hXi D ha hd
  let b := Λ.emb a
  let Y := (b + ·) ⁻¹' X
  have hY : IsClosed Y := hX.preimage (D₀.translation b)
  have he : Y = (-b + ·) '' X := by
    ext y
    constructor
    · intro hy
      exact ⟨b+y, hy, neg_add_cancel_left _ _⟩
    · rintro ⟨x, hx, rfl⟩
      change b + (-b + x) ∈ X
      rwa [add_neg_cancel_left]
  have hi : IsIrreducible Y := he.symm ▸ hXi.image _ (D₀.translation (-b)).continuousOn
  let e := AddMonoidHom.ofInjective Λ.emb_injective
  let F : AddMonoid.End Λ.emb.range :=
    (e.symm.trans (Λ.frob.trans e)).toAddMonoidHom
  have hf (x) : F (e x) = e (Λ.frob x) := by
    change e (Λ.frob (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  obtain ⟨P, hp, hp0⟩ := hP
  have hF := transfer_annihilator e Λ.frob.toAddMonoidHom F hf P hp0
  have hs : special Y := by
    apply D₀.invariant Λ.emb.range F P hp hF Y hY hi (e '' T a)
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hm : b + Λ.emb x ∈ ⋃ a ∈ A, D a :=
        mem_iUnion₂.mpr ⟨a, ha', Λ.emb x, ⟨x, hx, rfl⟩, rfl⟩
      rw [← hU] at hm
      exact hm.1
    · rw [he]
      refine (image_mono hd').trans ((image_closure_subset_closure_image
        (D₀.translation (-b))).trans (closure_mono ?_))
      rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, (neg_add_cancel_left b (Λ.emb x)).symm⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨Λ.frob x, (hT a ha').2.subset (mem_image_of_mem Λ.frob hx), (hf x).symm⟩
  have he' : (b + ·) '' Y = X := by
    rw [he, image_image]
    simp only [add_neg_cancel_left, image_id']
  exact he' ▸ D₀.translate b hs

public theorem InvariantCriterion.fromReduction {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k]
    (Λ : LocalModel p k E)
    (hP : ∃ P : ℤ[X], IsGoodPoly P ∧ aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0)
    (htf : ∀ x : Λ.FP, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0)
    (I : AddSubgroup E) {R : Type} [AddCommGroup R] [Finite R] (red : I →+ R)
    (hr : ∀ y : I, red y = 0 ↔ (y : E) ∈ Set.range Λ.emb)
    (Γ : AddSubgroup E) (hΓ : FiniteRank Γ) (hi : Γ ≤ I)
    (X : Set E) (hX : IsClosed X) (hXi : IsIrreducible X)
    (hd : X ⊆ closure (X ∩ Γ)) : special X := by
  obtain ⟨s, hs⟩ := generators_in_subgroup (finiteRank_preimage hΓ Λ.emb Λ.emb_injective)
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
    exact hX.preimage (D₀.translation _)
  have hyi : IsIrreducible Y := hXi.image _ (D₀.translation (-z)).continuousOn
  have hdY : Y ⊆ closure (Y ∩ Λ.emb '' Λ.V M) := by
    refine (image_mono hd').trans ((image_closure_subset_closure_image
      (D₀.translation (-z))).trans (closure_mono ?_))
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
  have hsy := local_piece D₀ Λ hP M hMR hfg hFM hMc Y hy hyi hdY
  have hh : (z + ·) '' Y = X := by
    unfold Y
    rw [image_image]
    simp only [add_neg_cancel_left, image_id']
  exact hh ▸ D₀.translate z hsy

end OrdinaryML.Honest
