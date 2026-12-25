-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Proofs.LocalTopology

/-! # The bilateral decomposition for a closed trace

Work on the subgroup consisting of points at finite depth. Intersections
with closed sets there are ordered by the closures of their images. The
two chart tests, compactness and openness then supply the hypotheses of
the local decomposition argument.
-/

open Set Topology TopologicalSpace
open scoped PowerSeries.WithPiTopology

namespace OrdinaryML
namespace Chart

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt]
    (Λ : LocalModel p k Pt)

variable (M : Submodule ℤ_[p] Λ.FP) (hFM : ∀ x ∈ M, Λ.frob x ∈ M)

include hFM in
private theorem forward_M {x : Λ.FP} (hx : x ∈ M) (n : ℕ) :
    (⇑Λ.frob)^[n] x ∈ M := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hFM _ ih

private def points (h : ∀ x ∈ M, Λ.frob x ∈ M) : AddSubgroup Λ.FP where
  carrier := Λ.V M
  zero_mem' := ⟨0, M.zero_mem⟩
  add_mem' := by
    rintro x y ⟨m, hx⟩ ⟨n, hy⟩
    refine ⟨n+m, ?_⟩
    have hadd (j : ℕ) : (⇑Λ.frob)^[j] (x+y) =
        (⇑Λ.frob)^[j] x + (⇑Λ.frob)^[j] y := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [Function.iterate_succ_apply', ih, map_add]
    rw [hadd]
    apply M.add_mem
    · rw [Function.iterate_add_apply]; exact forward_M Λ M h hx n
    · rw [add_comm n m, Function.iterate_add_apply]; exact forward_M Λ M h hy m
  neg_mem' := by
    rintro x ⟨n, hx⟩
    have hneg (j : ℕ) : (⇑Λ.frob)^[j] (-x) = - (⇑Λ.frob)^[j] x := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [Function.iterate_succ_apply', ih, map_neg]
    exact ⟨n, by rw [hneg]; exact M.neg_mem hx⟩

private def shift : AddAut (points Λ M hFM) where
  toFun x := ⟨Λ.frob x, by
    obtain ⟨m, hm⟩ := x.2
    refine ⟨m, ?_⟩
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hFM _ hm⟩
  invFun x := ⟨Λ.frob.symm x, by
    obtain ⟨m, hm⟩ := x.2
    refine ⟨m+1, ?_⟩
    rw [Function.iterate_succ_apply, AddEquiv.apply_symm_apply]
    exact hm⟩
  left_inv x := Subtype.ext (Λ.frob.symm_apply_apply x)
  right_inv x := Subtype.ext (Λ.frob.apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add Λ.frob (x : Λ.FP) y)

variable {W : Type} [AddCommGroup W] (e : W →+ Λ.FP) (F : ℤ →+ AddAut W)

omit [AddCommGroup Pt] [AddCommGroup W] in
/-- A closed trace is recovered by pulling back the closure of its image. -/
private theorem trace_order (f : W → Pt) [NoetherianSpace Pt] :
    {S : Set W | ∃ Y : Set Pt, IsClosed Y ∧ S = f ⁻¹' Y}.WellFoundedOn (· ⊂ ·) := by
  rw [wellFoundedOn_iff]
  apply Subrelation.wf _ (InvImage.wf (fun S => Closeds.closure (f '' S)) wellFounded_lt)
  rintro S T ⟨hst, ⟨Y, hY, rfl⟩, _⟩
  apply lt_of_le_not_ge
  · exact closure_mono (image_mono hst.1)
  · intro hle
    have h : closure (f '' T) ⊆ closure (f '' (f ⁻¹' Y)) := hle
    apply hst.2
    intro t ht
    exact closure_minimal (image_preimage_subset f Y) hY
      (h (subset_closure (mem_image_of_mem f ht)))

private theorem cut_trace (Y : Set Pt) (hY : IsClosed Y) (y : W) :
    ∃ Z : Set Pt, IsClosed Z ∧
      {u | Λ.emb (e u) ∈ Y ∧ ∀ j : ℤ, Λ.emb (e (u + F j y)) ∈ Y} =
        {u | Λ.emb (e u) ∈ Z} := by
  refine ⟨Y ∩ ⋂ j : ℤ, (Λ.emb (e (F j y)) + ·) ⁻¹' Y,
    hY.inter (isClosed_iInter fun j => hY.preimage (Λ.continuous_add_left _)), ?_⟩
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, map_add,
    add_comm (Λ.emb (e x))]

private theorem on_union (hMR : M ≤ Λ.PR) (hMfg : M.FG)
    (he : Function.Injective e) (hf : ∀ x, e (F 1 x) = Λ.frob (e x))
    (L : M →+ W) (hL : ∀ x : M, e (L x) = x)
    (hexh : ∀ x : W, ∃ n : ℕ, F (n : ℤ) x ∈ range L)
    (Y : Set Pt) (hY : IsClosed Y) (h : ∀ x ∈ M, Λ.frob x ∈ M) :
    ∃ A : Set W, A.Finite ∧ ∃ T : W → Set W, (∀ a ∈ A, F 1 '' T a = T a) ∧
      {x | Λ.emb (e x) ∈ Y} = ⋃ a ∈ A, (a + ·) '' T a := by
  let _ : Module.Finite ℤ_[p] M := Module.Finite.of_fg hMfg
  obtain ⟨τ, hK, ho, hclosed, hcont⟩ := topology Λ M hMR h e he F hf L hL
  let _ : NoetherianSpace Pt := Λ.noetherianSpace
  let f : W → Pt := fun x => Λ.emb (e x)
  have hPR : ∀ x ∈ range L, e x ∈ Λ.PR := by
    rintro _ ⟨v, rfl⟩
    rw [hL]
    exact hMR v.2
  refine theorem_B_from_charts_proof (k := k) F (trace_order f) ?_ ?_ hexh hK ho ?_ hcont
    ?_ ?_ _ ⟨Y, hY, rfl⟩
  · rintro _ ⟨Z, hZ, rfl⟩ y
    exact cut_trace Λ e F Z hZ y
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨Λ.frob x, h _ x.2⟩, he (by rw [hf, hL, hL])⟩
  · rintro _ ⟨Z, hZ, rfl⟩
    exact hclosed Z hZ
  · rintro _ ⟨Z, hZ, rfl⟩ N y _ hy
    exact bounded Λ e F hf hPR Z hZ N y hy
  · rintro _ ⟨Z, hZ, rfl⟩ y hy
    exact unbounded Λ e F hf hPR Z hZ y hy

end Chart

open Chart

public theorem theorem_B_proof_of_fg {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k]
    [CharP k p] [TopologicalSpace k] [DiscreteTopology k] {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt]
    (Λ : LocalModel p k Pt)
    (M : Submodule ℤ_[p] Λ.FP) (hMR : M ≤ Λ.PR) (hMfg : M.FG)
    (hFM : ∀ x ∈ M, Λ.frob x ∈ M)
    (X : Set Pt) (hX : IsClosed X) :
    ∃ A : Set Λ.FP, A.Finite ∧ A ⊆ Λ.V M ∧ ∃ T : Λ.FP → Set Λ.FP,
      (∀ a ∈ A, T a ⊆ Λ.V M ∧ Λ.frob '' T a = T a) ∧
      {x | x ∈ Λ.V M ∧ Λ.emb x ∈ X} = ⋃ a ∈ A, (a + ·) '' T a := by
  -- Compactness follows from the finite p-adic parametrization.
  let W := points Λ M hFM
  let e := W.subtype
  let F := zmultiplesHom (AddAut W) (shift Λ M hFM)
  have hf (x : W) : e (F 1 x) = Λ.frob (e x) := by
    simp only [F, zmultiplesHom_apply, one_zsmul]
    rfl
  let L : M →+ W :=
    { toFun := fun x => ⟨x, 0, x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hL (x : M) : e (L x) = x := rfl
  have hexh (x : W) : ∃ n : ℕ, F (n : ℤ) x ∈ range L := by
    obtain ⟨n, hn⟩ := x.2
    refine ⟨n, ⟨_, hn⟩, W.subtype_injective ?_⟩
    exact (iter Λ e F hf n x).symm
  obtain ⟨A, hA, T, hT, hX'⟩ := on_union Λ M e F hMR hMfg W.subtype_injective hf
    L hL hexh X hX hFM
  have hinv (x : W) : Function.invFun e (e x) = x :=
    Function.leftInverse_invFun W.subtype_injective x
  refine ⟨e '' A, hA.image _, ?_, fun a => e '' T (Function.invFun e a), ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.2
  · rintro _ ⟨x, hx, rfl⟩
    simp only [hinv]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨v, _, rfl⟩
      exact v.2
    · have hh := congrArg (fun S => e '' S) (hT x hx)
      simp only [image_image, hf] at hh ⊢
      exact hh
  · have hi : {x | x ∈ Λ.V M ∧ Λ.emb x ∈ X} = e '' {x | Λ.emb (e x) ∈ X} := by
      ext x
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨⟨x, hx⟩, h, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.2, hv⟩
    rw [hi, hX', biUnion_image]
    simp only [image_iUnion, hinv, image_image, map_add]

public theorem theorem_B_proof {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k]
    [CharP k p] [TopologicalSpace k] [DiscreteTopology k] {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt]
    (Λ : LocalModel p k Pt)
    (M : Submodule ℤ_[p] Λ.FP) (hMR : M ≤ Λ.PR) (hMfg : M.FG)
    (hFM : ∀ x ∈ M, Λ.frob x ∈ M) (_hMc : IsCompact (Λ.coord '' (M : Set Λ.FP)))
    (X : Set Pt) (hX : IsClosed X) :
    ∃ A : Set Λ.FP, A.Finite ∧ A ⊆ Λ.V M ∧ ∃ T : Λ.FP → Set Λ.FP,
      (∀ a ∈ A, T a ⊆ Λ.V M ∧ Λ.frob '' T a = T a) ∧
      {x | x ∈ Λ.V M ∧ Λ.emb x ∈ X} = ⋃ a ∈ A, (a + ·) '' T a :=
  theorem_B_proof_of_fg Λ M hMR hMfg hFM X hX

end OrdinaryML
