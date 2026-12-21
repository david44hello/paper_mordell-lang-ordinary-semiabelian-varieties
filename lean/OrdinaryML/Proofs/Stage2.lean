-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.World
public import OrdinaryML.Proofs.Bridges
public import OrdinaryML.Proofs.TheoremB
public import OrdinaryML.Proofs.Small

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # Finite rank, special subvarieties and quotients -/

open scoped PowerSeries.WithPiTopology
open Polynomial

namespace OrdinaryML

open Cardinal in
public theorem finiteRank_iff_rank {A : Type*} [AddCommGroup A] (Γ : AddSubgroup A) :
    FiniteRank Γ ↔ Module.rank ℤ Γ < ℵ₀ := by
  unfold FiniteRank
  change Module.Finite ℚ (TensorProduct ℤ ℚ Γ) ↔ _
  rw [← Module.rank_lt_aleph0_iff, IsFractionRing.rank_right_eq ℤ ℚ]
  have he := IsLocalizedModule.rank_eq (nonZeroDivisors ℤ) le_rfl (TensorProduct.mk ℤ ℚ Γ 1)
  exact iff_of_eq (congrArg (· < ℵ₀) he)

open Cardinal in
private theorem quotient_torsion {D : Type*} [AddCommGroup D]
    (N : Submodule ℤ D) (h : Module.rank ℤ D < ℵ₀)
    (he : Module.rank ℤ N = Module.rank ℤ D) : Module.IsTorsion ℤ (D ⧸ N) := by
  have hr := N.rank_quotient_add_rank
  rw [he] at hr
  have hq : Module.rank ℤ (D ⧸ N) < ℵ₀ :=
    lt_of_le_of_lt ((le_add_right le_rfl).trans hr.le) h
  have hs := congrArg Cardinal.toNat hr
  rw [Cardinal.toNat_add hq h] at hs
  exact Module.rank_eq_zero_iff_isTorsion.mp
    ((Cardinal.toNat_eq_zero.mp (show (Module.rank ℤ (D ⧸ N)).toNat = 0 by omega)).resolve_right (not_le.mpr hq))

open Cardinal in
public theorem sec1_finiteRank_iff_proof {A : Type*} [AddCommGroup A] (Γ : AddSubgroup A) :
    FiniteRank Γ ↔ ∃ Γ₀ : AddSubgroup A, Γ₀.FG ∧ ∀ x ∈ Γ, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Γ₀ := by
  rw [finiteRank_iff_rank]
  let i : Γ →ₗ[ℤ] A := Γ.subtype.toIntLinearMap
  constructor
  · intro h
    obtain ⟨s, hs, hi⟩ := exists_set_linearIndependent_of_isDomain ℤ Γ
    let N := Submodule.span ℤ s
    have hfg : N.FG :=
      Submodule.fg_def.mpr ⟨s, Set.finite_coe_iff.mp (mk_lt_aleph0_iff.mp (hs.trans_lt h)), rfl⟩
    have ht := quotient_torsion N h ((rank_span_set hi).trans hs)
    refine ⟨(N.map i).toAddSubgroup, (Submodule.fg_iff_addSubgroup_fg _).mp (hfg.map i), ?_⟩
    intro x hx
    let y : Γ := ⟨x, hx⟩
    obtain ⟨a, ha⟩ := @ht (Submodule.Quotient.mk y)
    refine ⟨a.val, mem_nonZeroDivisors_iff_ne_zero.mp a.prop, a.val • y, ?_, ?_⟩
    · change a.val • y ∈ N
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
      exact ha
    · exact map_zsmul Γ.subtype _ _
  · rintro ⟨B, hB, h⟩
    let N := B.toIntSubmodule.comap i
    have ht : Module.IsTorsion ℤ (Γ ⧸ N) := by
      intro x
      obtain ⟨y, rfl⟩ := N.mkQ_surjective x
      obtain ⟨m, hm, hy⟩ := h y y.2
      refine ⟨⟨m, mem_nonZeroDivisors_iff_ne_zero.mpr hm⟩, ?_⟩
      change m • N.mkQ y = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change i (m • y) ∈ B.toIntSubmodule
      rw [map_smul]
      exact hy
    have hfg : B.toIntSubmodule.FG := (Submodule.fg_iff_addSubgroup_fg _).mpr hB
    let _ : Module.Finite ℤ B.toIntSubmodule := Module.Finite.of_fg hfg
    let j := (i.comp N.subtype).codRestrict B.toIntSubmodule (fun x => x.2)
    have hj : Function.Injective j := fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg (fun z : B.toIntSubmodule => (z : A)) hxy))
    rw [← N.rank_quotient_add_rank, Module.rank_eq_zero_iff_isTorsion.mpr ht, zero_add]
    exact (LinearMap.rank_le_of_injective j hj).trans_lt (Module.rank_lt_aleph0 _ _)

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]

public theorem lemma_5_1_proof (W : SAWorld p L) (hW : W.Cited) :
    (∀ G (X : Set (W.Pt G)), IsClosed X → IsIrreducible X →
      (W.IsSpecial X ↔ W.HasDenseTorsionTranslate X)) ∧
    (∀ G H (f : W.Hom G H) (X : Set (W.Pt G)), IsClosed X → IsIrreducible X → W.IsSpecial X →
      W.IsSpecial (closure (W.hom f '' X))) ∧
    (∀ G (X Y : Set (W.Pt G)), IsClosed X → IsIrreducible X → W.IsSpecial X → IsClosed Y →
      IsIrreducible Y → W.IsSpecial Y → W.IsSpecial (closure (Set.image2 (· + ·) X Y))) ∧
    (∀ G H (f : W.Hom G H), W.IsIsogeny f → ∀ X : Set (W.Pt G), IsClosed X → IsIrreducible X →
      (W.IsSpecial X ↔ W.IsSpecial (closure (W.hom f '' X)))) :=
  ⟨hW.special_iff_denseTorsion, hW.special_closure_image, hW.special_closure_add,
    fun G H f hf X hX hXi =>
      ⟨hW.special_closure_image G H f X hX hXi, hW.special_of_closure_image G H f X hX hXi hf.2⟩⟩

open Set

/-- Irreducibility selects one dense piece of a finite cover of a dense set. -/
public theorem dense_piece {D I : Type*} [TopologicalSpace D] {X : Set D}
    (hi : IsIrreducible X) (T : I → Set D) {A : Set I} (ha : A.Finite)
    (hd : X ⊆ closure (⋃ i ∈ A, T i)) : ∃ i ∈ A, X ⊆ closure (T i) := by
  have h : X ⊆ ⋃ i ∈ A, closure (T i) := hd.trans
    (closure_minimal (iUnion₂_mono fun _ _ => subset_closure)
      (ha.isClosed_biUnion fun _ _ => isClosed_closure))
  clear hd
  induction A, ha using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hi.nonempty
    simpa using h hx
  | @insert a A _ hA ih =>
    rw [biUnion_insert] at h
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hi.2 _ _ isClosed_closure
      (hA.isClosed_biUnion fun _ _ => isClosed_closure) h with h' | h'
    · exact ⟨a, mem_insert _ _, h'⟩
    · obtain ⟨i, hi', h''⟩ := ih h'
      exact ⟨i, mem_insert_of_mem _ hi', h''⟩

/-- Evaluate an integral polynomial in an additive endomorphism at a point. -/
public theorem aeval_add_end_apply {D : Type*} [AddCommGroup D] (F : AddMonoid.End D)
    (P : ℤ[X]) (x : D) : aeval F P x =
      ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i • (⇑F)^[i] x := by
  let val : AddMonoid.End D →+ D :=
    { toFun := fun f => f x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change val (aeval F P) = _
  rw [aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  exact congrArg (P.coeff i • ·) (congrFun (AddMonoid.End.coe_pow _ F i) x)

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

/-- Translation of a whole inverse image only changes the translating point. -/
public theorem special_translate (W : SAWorld p L) {G : W.Obj} (a : W.Pt G)
    {X : Set (W.Pt G)} (hs : W.IsSpecial X) : W.IsSpecial ((a + ·) '' X) := by
  obtain ⟨b, H, H₀, ι, π, X₀, hi, hp, hc, hx, rfl⟩ := hs
  exact ⟨a+b, H, H₀, ι, π, X₀, hi, hp, hc, hx, by rw [image_image]; simp only [add_assoc]⟩

public theorem lemma_5_2_proof {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] (W : SAWorld p L) (hW : W.Cited) (G : W.Obj)
    (Λ : LocalModel p k (W.Pt G))
    (hP : ∃ P : ℤ[X], IsGoodPoly P ∧ aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0)
    (M : Submodule ℤ_[p] Λ.FP) (hMR : M ≤ Λ.PR) (hMfg : M.FG)
    (hFM : ∀ x ∈ M, Λ.frob x ∈ M) (hMc : IsCompact (Λ.coord '' (M : Set Λ.FP)))
    (X : Set (W.Pt G)) (hX : IsClosed X) (hXi : IsIrreducible X)
    (hd : X ⊆ closure (X ∩ Λ.emb '' Λ.V M)) : W.IsSpecial X := by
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
  have hY : IsClosed Y := hX.preimage (W.continuous_add_left G b)
  have he : Y = (-b + ·) '' X := by
    ext y
    constructor
    · intro hy
      exact ⟨b+y, hy, neg_add_cancel_left _ _⟩
    · rintro ⟨x, hx, rfl⟩
      change b + (-b + x) ∈ X
      rwa [add_neg_cancel_left]
  have hi : IsIrreducible Y := he.symm ▸ hXi.image _ (W.continuous_add_left G (-b)).continuousOn
  let e := AddMonoidHom.ofInjective Λ.emb_injective
  let F : AddMonoid.End Λ.emb.range :=
    (e.symm.trans (Λ.frob.trans e)).toAddMonoidHom
  have hf (x) : F (e x) = e (Λ.frob x) := by
    change e (Λ.frob (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  obtain ⟨P, hp, hp0⟩ := hP
  have hF := transfer_annihilator e Λ.frob.toAddMonoidHom F hf P hp0
  have hs : W.IsSpecial Y := by
    apply hW.special_of_dense_invariant G Λ.emb.range F P hp hF Y hY hi (e '' T a)
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hm : b + Λ.emb x ∈ ⋃ a ∈ A, D a :=
        mem_iUnion₂.mpr ⟨a, ha', Λ.emb x, ⟨x, hx, rfl⟩, rfl⟩
      rw [← hU] at hm
      exact hm.1
    · rw [he]
      refine (image_mono hd').trans ((image_closure_subset_closure_image
        (W.continuous_add_left G (-b))).trans (closure_mono ?_))
      rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, (neg_add_cancel_left b (Λ.emb x)).symm⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨Λ.frob x, (hT a ha').2.subset (mem_image_of_mem Λ.frob hx), (hf x).symm⟩
  have he' : (b + ·) '' Y = X := by
    rw [he, image_image]
    simp only [add_neg_cancel_left, image_id']
  exact he' ▸ special_translate W b hs

public theorem lemma_7_1_proof (W : SAWorld p L) {G Q : W.Obj} (hG : W.InClass G)
    (q : W.Hom G Q) (hq : Function.Surjective (W.hom q)) : W.InClass Q := by
  obtain ⟨A, C, f, ho, hc, hfg⟩ := hG
  let g := W.comp f q
  have hsur : Function.Surjective (W.hom g) := by
    rw [show W.hom g = _ from W.hom_comp f q]
    exact hq.comp hfg.1
  let l := W.comp (W.inl (A := A) (B := C)) g
  let r := W.comp (W.inr (A := A) (B := C)) g
  obtain ⟨U, s, ι, hι, hs, hfac⟩ := W.exists_image l
  have hu : W.IsOrdinary U := by
    obtain ⟨b, d, hb, hd, hbd⟩ := W.exists_complement_ranks s hs
    exact (lemma_7_1_rank_split_proof _ _ _ _ (W.pRank_le_abDim U) hbd
      (hb.symm.trans (ho.trans hd))).1
  let B := (W.hom ι).range.comap (W.hom r)
  have hB : IsClosed (B : Set (W.Pt C)) :=
    (W.isClosedEmbedding_of_isImmersion ι hι).isClosed_range.preimage (W.continuous_hom r)
  obtain ⟨D, j, hj, hd, hsum, hfin⟩ := W.exists_constant_complement C hc B hB
  let t : W.Hom (W.prod U D) Q :=
    W.add (W.comp W.fst ι) (W.comp W.snd (W.comp j r))
  have ht (z : W.Pt (W.prod U D)) :
      W.hom t z = W.hom ι (W.hom W.fst z) + W.hom r (W.hom j (W.hom W.snd z)) := by
    simp only [t, W.hom_add, W.hom_comp, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
  refine ⟨U, D, t, hu, hd, ?_, ?_⟩
  · intro x
    obtain ⟨z, rfl⟩ := hsur x
    have hsplit : W.hom g z = W.hom l (W.hom W.fst z) + W.hom r (W.hom W.snd z) := by
      simp only [l, r, W.hom_comp, AddMonoidHom.comp_apply]
      rw [← map_add, W.hom_inl_add_inr]
    obtain ⟨b, hb, d, he⟩ := hsum (W.hom W.snd z)
    obtain ⟨u, hu'⟩ : ∃ u, W.hom ι u = W.hom r b := hb
    refine ⟨W.hom W.inl (W.hom s (W.hom W.fst z) + u) + W.hom W.inr d, ?_⟩
    rw [ht, map_add (W.hom W.fst), map_add (W.hom W.snd), W.hom_fst_inl,
      W.hom_fst_inr, W.hom_snd_inl, W.hom_snd_inr, add_zero, zero_add, map_add,
      hfac, hu', hsplit, he, map_add (W.hom r), add_assoc]
  · let π : W.Pt (W.prod U D) → W.Pt C := fun z => W.hom j (W.hom W.snd z)
    have hk (z) (hz : z ∈ (W.hom t).ker.carrier) :
        W.hom ι (W.hom W.fst z) + W.hom r (π z) = 0 :=
      (ht z).symm.trans hz
    have him : π '' (W.hom t).ker.carrier ⊆ (B : Set (W.Pt C)) ∩ Set.range (W.hom j) := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨-W.hom W.fst z, ?_⟩, W.hom W.snd z, rfl⟩
      rw [map_neg, eq_neg_of_add_eq_zero_left (hk z hz), neg_neg]
    refine (hfin.subset him).of_finite_image ?_
    intro z hz w hw he
    have hsnd : W.hom W.snd z = W.hom W.snd w := W.injective_of_isImmersion j hj he
    have hfst : W.hom W.fst z = W.hom W.fst w := by
      apply W.injective_of_isImmersion ι hι
      rw [eq_neg_of_add_eq_zero_left (hk z hz), eq_neg_of_add_eq_zero_left (hk w hw), he]
    exact (W.hom_inl_add_inr z).symm.trans (by rw [hfst, hsnd, W.hom_inl_add_inr])

end OrdinaryML
