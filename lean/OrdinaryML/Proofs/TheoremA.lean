-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Proofs.Prop61

/-! # Theorem A. Removing the field restriction

Induct on dimension after taking the full stabilizer quotient. Only the
closed sets arising from nonsingleton torsion pieces need induction at
a strictly smaller dimension.
-/

open Set Topology TopologicalSpace

namespace OrdinaryML
namespace Descent

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
variable (W : SAWorld p L) {G : W.Obj}

private theorem closed_translate (a : W.Pt G) {X : Set (W.Pt G)} (hX : IsClosed X) :
    IsClosed ((a + ·) '' X) := by
  have he : (a + ·) '' X = (-a + ·) ⁻¹' X := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      change -a + (a + w) ∈ X
      rwa [neg_add_cancel_left]
    · intro hx
      exact ⟨-a+x, hx, add_neg_cancel_left _ _⟩
  rw [he]
  exact hX.preimage (W.continuous_add_left G _)

private abbrev fullTop (D : Type) [TopologicalSpace D] [IrreducibleSpace D] :
    OrderTop (IrreducibleCloseds D) where
  top := ⟨univ, IrreducibleSpace.isIrreducible_univ D, isClosed_univ⟩
  le_top s := subset_univ (s : Set D)

open Order in
private theorem dim_lt_of_proper_translate (hg : W.GeomSec7)
    {X Z : Set (W.Pt G)} (hi : IsIrreducible X) (hz : IsClosed Z)
    (hzi : IsIrreducible Z) (a : W.Pt G) (h : (a + ·) '' Z ⊂ X) :
    topologicalKrullDim Z < topologicalKrullDim X := by
  let _ : IrreducibleSpace X := isIrreducible_iff_irreducibleSpace.mp hi
  let _ : IrreducibleSpace Z := isIrreducible_iff_irreducibleSpace.mp hzi
  let _ := fullTop X
  let _ := fullTop Z
  let e : W.Pt G ≃ₜ W.Pt G :=
    { toFun := (a + ·)
      invFun := (-a + ·)
      left_inv := fun x => neg_add_cancel_left a x
      right_inv := fun x => add_neg_cancel_left a x
      continuous_toFun := W.continuous_add_left G _
      continuous_invFun := W.continuous_add_left G _ }
  let f : Z → X := fun x => ⟨e x, h.1 (mem_image_of_mem _ x.2)⟩
  have hf : IsInducing f := IsInducing.of_comp
    ((e.continuous.comp continuous_subtype_val).subtype_mk _) continuous_subtype_val
    (e.isInducing.comp IsInducing.subtypeVal)
  let g := IrreducibleCloseds.map f hf.continuous
  have hs : StrictMono g := IrreducibleCloseds.map_strictMono_of_isInducing hf
  have hlt : g ⊤ < ⊤ := by
    apply lt_of_le_not_ge le_top
    intro hge
    apply h.2
    intro x hx
    have hm : (⟨x, hx⟩ : X) ∈ (g ⊤ : Set X) := hge (show (⟨x, hx⟩ : X) ∈
      (⊤ : IrreducibleCloseds X) from trivial)
    unfold g at hm
    rw [IrreducibleCloseds.coe_map] at hm
    have hh : closure (f '' (↑(⊤ : IrreducibleCloseds Z) : Set Z)) ⊆
        Subtype.val ⁻¹' ((a + ·) '' Z) := by
      apply closure_minimal _ ((closed_translate W a hz).preimage continuous_subtype_val)
      rintro _ ⟨z, _, rfl⟩
      exact ⟨_, z.2, rfl⟩
    exact hh hm
  have hfin : height (g ⊤) < ⊤ := by
    rw [← WithBot.coe_lt_coe, WithBot.coe_top]
    exact (height_le_krullDim _).trans_lt
      ((topologicalKrullDim_subspace_le (W.Pt G) X).trans_lt (hg.krullDim_lt_top G))
  unfold topologicalKrullDim
  rw [← height_top_eq_krullDim, ← height_top_eq_krullDim, WithBot.coe_lt_coe]
  exact (height_le_height_apply_of_strictMono g hs ⊤).trans_lt (height_strictMono hlt hfin)

private def free (X : Set (W.Pt G)) : Prop :=
  ∀ g : W.Pt G, (g + ·) '' X = X → g = 0

private theorem translate_eq (hg : W.GeomSec7) {X : Set (W.Pt G)}
    (hX : IsClosed X) (hi : IsIrreducible X) (a : W.Pt G) (h : (a + ·) '' X ⊆ X) :
    (a + ·) '' X = X := by
  by_contra hn
  exact (lt_irrefl _ (dim_lt_of_proper_translate W hg hi hX hi a
    (ssubset_iff_subset_ne.mpr ⟨h, hn⟩)))

private theorem dim_centres (hg : W.GeomSec7) {X Y Z : Set (W.Pt G)}
    (hi : IsIrreducible X) (hf : free W X) (hy : Y.Nontrivial)
    (hz : IsClosed Z) (hzi : IsIrreducible Z) (hc : ∀ z ∈ Z, ∀ y ∈ Y, z + y ∈ X) :
    topologicalKrullDim Z < topologicalKrullDim X := by
  by_contra hn
  have hh (a) (ha : a ∈ Y) : (a + ·) '' Z = X := by
    by_contra hne
    apply hn
    apply dim_lt_of_proper_translate W hg hi hz hzi a
    refine ssubset_iff_subset_ne.mpr ⟨?_, hne⟩
    rintro _ ⟨z, h, rfl⟩
    change a + z ∈ X
    rw [add_comm]
    exact hc z h a ha
  obtain ⟨a, ha, b, hb, hab⟩ := hy
  apply hab
  apply sub_eq_zero.mp
  apply hf
  calc
    (a - b + ·) '' X = (a - b + ·) '' ((b + ·) '' Z) := by rw [hh b hb]
    _ = (a + ·) '' Z := by rw [image_image]; simp only [← add_assoc, sub_add_cancel]
    _ = X := hh a ha


private def centres (X Y : Set (W.Pt G)) : Set (W.Pt G) :=
  {w | ∀ y ∈ Y, w + y ∈ X}

private theorem closed_centres {X : Set (W.Pt G)} (hx : IsClosed X) (Y : Set (W.Pt G)) :
    IsClosed (centres W X Y) := by
  have he : centres W X Y = ⋂ y ∈ Y, (y + ·) ⁻¹' X := by
    ext w
    simp only [centres, mem_ofPred_eq, mem_iInter, mem_preimage, add_comm w]
  rw [he]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    hx.preimage (W.continuous_add_left G y)

/-- Select a minimal closed set of centres whose sums already cover X
densely. Minimality gives both irreducibility and density of group points. -/
private theorem minimal_centres {X Y : Set (W.Pt G)} (hx : IsClosed X)
    (hi : IsIrreducible X) (D : Set (W.Pt G))
    (hd : X ⊆ closure (image2 (· + ·) (centres W X Y ∩ D) Y)) :
    ∃ Z ⊆ centres W X Y, IsClosed Z ∧ IsIrreducible Z ∧ Z ⊆ closure (Z ∩ D) ∧
      X = closure (image2 (· + ·) Z Y) := by
  let _ := W.noetherianSpace G
  let sums (S : Set (W.Pt G)) := closure (image2 (· + ·) (S ∩ D) Y)
  let C : Set (Closeds (W.Pt G)) :=
    {s | (s : Set (W.Pt G)) ⊆ centres W X Y ∧ X ⊆ sums s}
  obtain ⟨z, ⟨hz, hcov⟩, hmin⟩ := wellFounded_lt.has_min C
    ⟨⟨_, closed_centres W hx Y⟩, Subset.rfl, hd⟩
  let Z : Set (W.Pt G) := z
  have hc : IsClosed Z := z.isClosed
  have hsmall (S : Set (W.Pt G)) (hs : IsClosed S) (hle : S ⊆ Z) (h : X ⊆ sums S) : Z ⊆ S := by
    by_contra hn
    exact hmin ⟨S, hs⟩ ⟨hle.trans hz, h⟩ (lt_of_le_not_ge hle hn)
  have hne : Z.Nonempty := by
    by_contra! h
    obtain ⟨x, hxx⟩ := hi.nonempty
    have ht : x ∈ sums Z := hcov hxx
    simp [sums, h] at ht
  refine ⟨Z, hz, hc, ⟨hne, ?_⟩, ?_, ?_⟩
  · apply isPreirreducible_iff_isClosed_union_isClosed.mpr
    intro S T hs ht hst
    have hu : Z = (Z ∩ S) ∪ (Z ∩ T) := by
      rw [← inter_union_distrib_left, inter_eq_self_of_subset_left hst]
    have h : X ⊆ sums (Z ∩ S) ∪ sums (Z ∩ T) := by
      have he : X ⊆ sums Z := hcov
      rw [hu] at he
      simpa only [sums, union_inter_distrib_right, image2_union_left, closure_union] using he
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hi.2 _ _ isClosed_closure
      isClosed_closure h with h' | h'
    · exact Or.inl ((hsmall _ (hc.inter hs) inter_subset_left h').trans inter_subset_right)
    · exact Or.inr ((hsmall _ (hc.inter ht) inter_subset_left h').trans inter_subset_right)
  · apply hsmall _ isClosed_closure (closure_minimal inter_subset_left hc)
    exact hcov.trans (closure_mono (image2_subset
      (subset_inter subset_closure inter_subset_right) Subset.rfl))
  · apply Subset.antisymm
    · exact hcov.trans (closure_mono (image2_subset inter_subset_left Subset.rfl))
    · exact closure_minimal (image2_subset_iff.mpr fun w hw => hz hw) hx

open scoped ENat in
private def smaller (n : WithBot ℕ∞) : Prop :=
  ∀ (H : W.Obj), W.InClass H → ∀ (Γ : AddSubgroup (W.Pt H)), FiniteRank Γ →
    ∀ X : Set (W.Pt H), IsClosed X → IsIrreducible X → X ⊆ closure (X ∩ Γ) →
      topologicalKrullDim X < n → W.IsSpecial X

private theorem avoid_large_piece (hW : W.Cited) (hg : W.GeomSec7) (hG : W.InClass G)
    {X Y : Set (W.Pt G)} (hx : IsClosed X) (hi : IsIrreducible X) (hf : free W X)
    (hy : IsClosed Y) (hyi : IsIrreducible Y) (hyt : Y ⊆ closure (Y ∩ {y | IsOfFinAddOrder y}))
    (hyn : Y.Nontrivial) (D : AddSubgroup (W.Pt G)) (hr : FiniteRank D)
    (ih : smaller W (topologicalKrullDim X)) (hns : ¬ W.IsSpecial X) :
    ¬ X ⊆ closure (image2 (· + ·) (centres W X Y ∩ D) Y) := by
  intro hd
  obtain ⟨Z, hz, hc, hzi, hzd, he⟩ := minimal_centres W hx hi D hd
  have hdim := dim_centres W hg hi hf hyn hc hzi (fun _ h => hz h)
  have hzs := ih G hG D hr Z hc hzi hzd hdim
  have hys : W.IsSpecial Y := by
    apply (hW.special_iff_denseTorsion G Y hy hyi).mpr
    exact ⟨0, by simpa only [zero_add, image_id'] using hyt⟩
  apply hns
  rw [he]
  exact hW.special_closure_add G Z Y hc hzi hzs hy hyi hys


private theorem avoid_union {B ι : Type} [TopologicalSpace B] {X : Set B}
    (hi : IsIrreducible X) {I : Set ι} (hI : I.Finite) (T : ι → Set B)
    (hc : ∀ i ∈ I, IsClosed (T i)) (ha : ∀ i ∈ I, ¬X ⊆ T i) :
    ¬X ⊆ ⋃ i ∈ I, T i := by
  intro h
  obtain ⟨i, hi', hh⟩ := dense_piece hi T hI (h.trans subset_closure)
  exact ha i hi' (by rwa [(hc i hi').closure_eq] at hh)

private theorem adjoin_torsion {B : Type} [AddCommGroup B] {Γ : AddSubgroup B}
    (hΓ : FiniteRank Γ) : FiniteRank (Γ ⊔ AddCommGroup.torsion B) := by
  obtain ⟨Γ₀, hf, h⟩ := (sec1_finiteRank_iff_proof Γ).mp hΓ
  apply (sec1_finiteRank_iff_proof _).mpr
  refine ⟨Γ₀, hf, ?_⟩
  intro x hx
  obtain ⟨y, hy, t, ht, rfl⟩ := AddSubgroup.mem_sup.mp hx
  obtain ⟨m, hm, hmy⟩ := h y hy
  obtain ⟨n, hn, hnt⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp
    ((AddCommGroup.mem_torsion _).mp ht)
  refine ⟨n*m, mul_ne_zero hn hm, ?_⟩
  rw [smul_add, mul_smul, mul_comm n m, mul_smul, hnt, smul_zero, add_zero]
  exact Γ₀.zsmul_mem hmy n

/-- On the complement of one proper closed set the translates of
nonsingleton pieces do not contribute. The remaining choices come from
at most `b` singleton translates, each with its own torsion shift `ζ j`. -/
private theorem uniform_bound (hW : W.Cited) (Ar : W.Arith) (h7 : W.CitedSec7 Ar)
    (hg : W.GeomSec7) (hG : W.InClass G) {Γ Γ₀ : AddSubgroup (W.Pt G)}
    (hΓ : FiniteRank Γ) (hfg : Γ₀.FG)
    (hdiv : ∀ a ∈ Γ, ∃ m : ℤ, m ≠ 0 ∧ m • a ∈ Γ₀)
    {X : Set (W.Pt G)} (hx : IsClosed X) (hi : IsIrreducible X) (hf : free W X)
    (hd : X ⊆ closure (X ∩ Γ)) (ih : smaller W (topologicalKrullDim X))
    (hns : ¬ W.IsSpecial X) :
    ∃ (E : Set (W.Pt G)) (b : ℕ), IsClosed E ∧ ¬ X ⊆ E ∧
      ∀ a ∈ Γ, ∃ f : Fin b → W.Pt G, ∀ x ∈ X, x ∉ E → IsOfFinAddOrder (x-a) → x ∈ range f := by
  obtain ⟨n, b, Y, hy, hu⟩ := h7.uniform_torsion G X Γ₀ hx hi hf hfg
    (hd.trans (closure_mono (fun x h => ⟨h.1, hdiv x h.2⟩)))
  let D := Γ ⊔ AddCommGroup.torsion (W.Pt G)
  let I := {i : Fin n | (Y i).Nontrivial}
  let T (i : Fin n) := closure (image2 (· + ·) (centres W X (Y i) ∩ D) (Y i))
  have hI : I.Finite := Set.toFinite _
  have hc : ∀ i ∈ I, IsClosed (T i) := fun _ _ => isClosed_closure
  have ha : ∀ i ∈ I, ¬X ⊆ T i := fun i h =>
    avoid_large_piece W hW hg hG hx hi hf (hy i).1 (hy i).2.1 (hy i).2.2 h D
      (adjoin_torsion hΓ) ih hns
  refine ⟨⋃ i ∈ I, T i, b, hI.isClosed_biUnion hc, avoid_union hi hI T hc ha, ?_⟩
  intro a hag
  obtain ⟨k, hkb, idx, ζ, hζ, hcov, hsub⟩ := hu a (hdiv a hag)
  let y (i : Fin n) := (hy i).2.1.nonempty.some
  refine ⟨fun j : Fin b =>
    if hjk : j.1 < k then a + ζ ⟨j.1, hjk⟩ + y (idx ⟨j.1, hjk⟩) else 0, ?_⟩
  intro x hx' hn ht
  obtain ⟨j, z, hz, he⟩ := mem_iUnion.mp (hcov ⟨⟨x, hx', rfl⟩, ht⟩)
  have ham : a + ζ j ∈ D := AddSubgroup.mem_sup.mpr
    ⟨a, hag, ζ j, (AddCommGroup.mem_torsion _).mpr (hζ j), rfl⟩
  have hzx : a + ζ j + z = x := by
    rw [add_assoc, show ζ j + z = x - a from he, add_sub_cancel]
  have hw : a + ζ j ∈ centres W X (Y (idx j)) := by
    intro w hw
    obtain ⟨v, hv, hv'⟩ := hsub j ⟨w, hw, rfl⟩
    rw [add_assoc, ← show v - a = ζ j + w from hv', add_sub_cancel]
    exact hv
  have hs : (Y (idx j)).Subsingleton := by
    apply not_nontrivial_iff.mp
    intro hne
    apply hn
    refine mem_iUnion₂.mpr ⟨idx j, hne, subset_closure ?_⟩
    exact ⟨_, ⟨hw, ham⟩, z, hz, hzx⟩
  have hjb : j.1 < b := lt_of_lt_of_le j.2 hkb
  refine ⟨⟨j.1, hjb⟩, ?_⟩
  simp only [j.2, ↓reduceDIte]
  change a + ζ j + y (idx j) = x
  rw [hs (show y (idx j) ∈ Y (idx j) from (hy (idx j)).2.1.nonempty.some_mem) hz, hzx]


omit [IsAlgClosed L] in
private theorem le_perf (K : Subfield L) : K ≤ perfSub K :=
  fun x hx => (perfectClosure K L).algebraMap_mem ⟨x, hx⟩

/-- Count the conjugates of a difference by ordered pairs of the
possible conjugates of the original point. -/
private theorem orbit_degree (Ar : W.Arith) (K : Subfield L) (hG : Ar.DefOver K G)
    (x : W.Pt G) (σ : L ≃ₐ[perfSub K] L)
    (ht : IsOfFinAddOrder (Ar.act (perfSub K) G σ x - x))
    {b : ℕ} (f : Fin b → W.Pt G)
    (h : ∀ τ, Ar.act (perfSub K) G τ x ∈ range f) :
    Module.finrank (perfSub K)
      (Ar.ptField (perfSub K) G (Ar.act (perfSub K) G σ x - x)) ≤ b ^ 2 := by
  let t := Ar.act (perfSub K) G σ x - x
  let d (ij : Fin b × Fin b) := f ij.1 - f ij.2
  have hG' := Ar.defOver_mono _ _ G (le_perf K) hG
  have hsub : (range fun τ => Ar.act (perfSub K) G τ t) ⊆ d '' univ := by
    rintro _ ⟨τ, rfl⟩
    obtain ⟨i, hi⟩ := h (τ * σ)
    obtain ⟨j, hj⟩ := h τ
    refine ⟨(i,j), trivial, ?_⟩
    change f i - f j = Ar.act (perfSub K) G τ (Ar.act (perfSub K) G σ x - x)
    rw [hi, hj, Ar.act_mul _ _ hG', map_sub]
  have hcard := (Ar.finrank_ptField_le_orbit K G hG t ht).trans
    ((encard_le_encard hsub).trans (encard_image_le d univ))
  simpa only [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin,
    ← sq, Nat.cast_le] using hcard

private theorem galois_differences (Ar : W.Arith) (h7 : W.CitedSec7 Ar)
    (K : Subfield L) (hK : SubfieldFG K) (hG : Ar.DefOver K G)
    {X E : Set (W.Pt G)} (hX : X ∈ Ar.ClosedOver K G) (hE : E ∈ Ar.ClosedOver K G)
    (Γ : AddSubgroup (W.Pt G))
    (hdiv : ∀ a ∈ Γ, ∃ m : ℤ, m ≠ 0 ∧ m • a ∈ Ar.Rat K G)
    {b : ℕ} (hb : ∀ a ∈ Γ, ∃ f : Fin b → W.Pt G,
      ∀ x ∈ X, x ∉ E → IsOfFinAddOrder (x-a) → x ∈ range f) :
    ∃ T : Set (W.Pt G), T.Finite ∧ ∀ a ∈ Γ, a ∈ X → a ∉ E →
      ∀ σ, Ar.act (perfSub K) G σ a - a ∈ T := by
  refine ⟨_, h7.finite_torsion_small_degree K hK G hG (b^2+1) (Nat.succ_pos _), ?_⟩
  intro a ha hx he σ
  have hk := le_perf K
  have hg := Ar.defOver_mono _ _ G hk hG
  obtain ⟨m, hm, hm'⟩ := hdiv a ha
  obtain ⟨f, hf⟩ := hb a ha
  have ht (τ) : IsOfFinAddOrder (Ar.act (perfSub K) G τ a - a) := by
    apply isOfFinAddOrder_iff_zsmul_eq_zero.mpr
    refine ⟨m, hm, ?_⟩
    rw [smul_sub, ← map_zsmul, Ar.act_rat _ _ hg τ _ (Ar.rat_mono _ _ G hk hm'), sub_self]
  refine ⟨ht σ, Nat.lt_succ_of_le (orbit_degree W Ar K hG a σ (ht σ) f ?_)⟩
  intro τ
  apply hf _ _ _ (ht τ)
  · exact (Ar.act_closedOver _ G hg τ X (Ar.closedOver_mono _ _ G X hk hX)).subset
      (mem_image_of_mem _ hx)
  · intro hmE
    obtain ⟨x, hxe, hxa⟩ := (Ar.act_closedOver _ G hg τ E
      (Ar.closedOver_mono _ _ G E hk hE)).symm.subset hmE
    exact he ((Ar.act _ G τ).injective hxa ▸ hxe)

private theorem rational_dense (Ar : W.Arith) (hg : W.GeomSec7)
    (K : Subfield L) (hG : Ar.DefOver K G) {X E : Set (W.Pt G)}
    (hX : X ∈ Ar.ClosedOver K G) (hx : IsClosed X) (hi : IsIrreducible X) (hf : free W X)
    (hc : IsClosed E) (hne : ¬ X ⊆ E)
    (Γ : AddSubgroup (W.Pt G)) (hd : X ⊆ closure (X ∩ Γ))
    (hdiv : ∀ a ∈ Γ, ∃ m : ℤ, m ≠ 0 ∧ m • a ∈ Ar.Rat K G)
    (T : Set (W.Pt G)) (ht : T.Finite)
    (hT : ∀ a ∈ Γ, a ∈ X → a ∉ E → ∀ σ, Ar.act (perfSub K) G σ a - a ∈ T) :
    X ⊆ closure (X ∩ (↑(Γ ⊓ Ar.Rat (perfSub K) G) : Set (W.Pt G))) := by
  let I := T \ {0}
  let Z (t : W.Pt G) := (t + ·) ⁻¹' X
  have hI : I.Finite := ht.subset sdiff_subset
  have hz (t) (_ : t ∈ I) : IsClosed (Z t) := hx.preimage (W.continuous_add_left G t)
  have hn (t) (hit : t ∈ I) : ¬X ⊆ Z t := by
    intro h
    have hle : (t + ·) '' X ⊆ X := image_subset_iff.mpr h
    exact hit.2 (hf t (translate_eq W hg hx hi t hle))
  let S := E ∪ ⋃ t ∈ I, Z t
  have hS : IsClosed S := hc.union (hI.isClosed_biUnion hz)
  have hnot : ¬ X ⊆ S := by
    intro he
    exact (isPreirreducible_iff_isClosed_union_isClosed.mp hi.2 _ _ hc
      (hI.isClosed_biUnion hz) he).elim hne (avoid_union hi hI Z hz hn)
  apply Or.resolve_left _ hnot
  apply isPreirreducible_iff_isClosed_union_isClosed.mp hi.2 _ _ hS isClosed_closure
  refine hd.trans (closure_minimal ?_ (hS.union isClosed_closure))
  rintro a ⟨ha, haΓ⟩
  by_cases hs : a ∈ S
  · exact Or.inl hs
  have he : a ∉ E := fun h => hs (Or.inl h)
  refine Or.inr (subset_closure ⟨ha, haΓ, Ar.rat_perf_of_fixed K G hG a (hdiv a haΓ) ?_⟩)
  intro σ
  by_contra hne'
  let t := Ar.act (perfSub K) G σ a - a
  have hit : t ∈ I := ⟨hT a haΓ ha he σ, sub_ne_zero.mpr hne'⟩
  apply hs
  refine Or.inr (mem_iUnion₂.mpr ⟨t, hit, ?_⟩)
  change Ar.act (perfSub K) G σ a - a + a ∈ X
  rw [sub_add_cancel]
  have hk := le_perf K
  exact (Ar.act_closedOver _ G (Ar.defOver_mono _ _ G hk hG) σ X
    (Ar.closedOver_mono _ _ G X hk hX)).subset (mem_image_of_mem _ ha)


private theorem trivial_case (hW : W.Cited) (Ar : W.Arith)
    (hprop61 : ∀ (G : W.Obj), W.InClass G → ∀ (K₀ : Subfield L), SubfieldFG K₀ →
      Ar.DefOver K₀ G → ∀ (Γ : AddSubgroup (W.Pt G)), FiniteRank Γ →
      Γ ≤ Ar.Rat (perfSub K₀) G → ∀ (X : Set (W.Pt G)), X ∈ Ar.ClosedOver K₀ G →
      IsIrreducible X → X ⊆ closure (X ∩ Γ) → W.IsSpecial X)
    (h7 : W.CitedSec7 Ar) (hg : W.GeomSec7) (hG : W.InClass G)
    (Γ : AddSubgroup (W.Pt G)) (hΓ : FiniteRank Γ)
    (X : Set (W.Pt G)) (hx : IsClosed X) (hi : IsIrreducible X)
    (hd : X ⊆ closure (X ∩ Γ)) (hf : free W X)
    (ih : smaller W (topologicalKrullDim X)) : W.IsSpecial X := by
  classical
  by_contra hns
  obtain ⟨B, hB, hdiv⟩ := (sec1_finiteRank_iff_proof Γ).mp hΓ
  obtain ⟨E, b, he, hne, hb⟩ :=
    uniform_bound W hW Ar h7 hg hG hΓ hB hdiv hx hi hf hd ih hns
  obtain ⟨s, hs, hs'⟩ := (AddSubgroup.fg_iff B).mp hB
  obtain ⟨S, rfl⟩ := hs'.exists_finset_coe
  have hbot : SubfieldFG (⊥ : Subfield L) := ⟨∅, by simp⟩
  obtain ⟨K, _, hK, hGK, hdef, hS⟩ := Ar.exists_fg ⊥ hbot G {X,E} S (by
    intro Z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption)
  have hX := hdef X (by simp)
  have hE := hdef E (by simp)
  have hBK : B ≤ Ar.Rat K G := by
    rw [← hs]
    exact (AddSubgroup.closure_le _).mpr hS
  have hdiv' (a) (ha : a ∈ Γ) : ∃ m : ℤ, m ≠ 0 ∧ m • a ∈ Ar.Rat K G := by
    obtain ⟨m, hm, h⟩ := hdiv a ha
    exact ⟨m, hm, hBK h⟩
  obtain ⟨T, ht, hT⟩ := galois_differences W Ar h7 K hK hGK hX hE Γ hdiv' hb
  have hden := rational_dense W Ar hg K hGK hX hx hi hf he hne Γ hd hdiv' T ht hT
  have hr : FiniteRank (Γ ⊓ Ar.Rat (perfSub K) G) :=
    (sec1_finiteRank_iff_proof _).mpr ⟨B, hB, fun a ha => hdiv a ha.1⟩
  exact hns (hprop61 G hG K hK hGK _ hr inf_le_right X hX hi hden)

/-- Saturation and removal of all translations fixing the set. -/
private theorem quotient_trace {Q : W.Obj} (ρ : W.Hom G Q)
    (hs : Function.Surjective (W.hom ρ)) (X : Set (W.Pt G)) (hx : IsClosed X)
    (hk : ∀ g, W.hom ρ g = 0 ↔ (g + ·) '' X = X) :
    W.hom ρ ⁻¹' (W.hom ρ '' X) = X ∧ IsClosed (W.hom ρ '' X) ∧ free W (W.hom ρ '' X) := by
  have hsat : W.hom ρ ⁻¹' (W.hom ρ '' X) = X := by
    apply Subset.antisymm _ (subset_preimage_image _ _)
    rintro x ⟨y, hy, he⟩
    have he' := (hk (x-y)).mp (by rw [map_sub, he, sub_self])
    exact he'.subset ⟨y, hy, sub_add_cancel _ _⟩
  have hquot := (W.isOpenMap_of_surjective ρ hs).isQuotientMap (W.continuous_hom ρ) hs
  refine ⟨hsat, hquot.isCoinducing.isClosed_preimage.mp (by rwa [hsat]), ?_⟩
  intro g hg
  obtain ⟨v, rfl⟩ := hs g
  apply (hk v).mpr
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    apply hsat.subset
    change W.hom ρ (v + z) ∈ W.hom ρ '' X
    rw [map_add]
    exact hg.subset (mem_image_of_mem _ (mem_image_of_mem _ hz))
  · intro h
    obtain ⟨w, hw, he⟩ := hg.symm.subset (mem_image_of_mem (W.hom ρ) h)
    refine ⟨-v+x, hsat.subset ?_, add_neg_cancel_left v x⟩
    change W.hom ρ (-v+x) ∈ W.hom ρ '' X
    rw [map_add, map_neg, ← show W.hom ρ v + w = W.hom ρ x from he, neg_add_cancel_left]
    exact hw


private theorem range_closed {D : W.Obj} (f : W.Hom D G) :
    IsClosed (range (W.hom f)) := by
  obtain ⟨U, s, ι, hi, hs, hf⟩ := W.exists_image f
  have he : range (W.hom f) = range (W.hom ι) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, hf y⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hs y
      exact ⟨z, (hf z).symm⟩
  rw [he]
  exact (W.isClosedEmbedding_of_isImmersion _ hi).isClosed_range

/-- A finite union of closed cosets covering an irreducible set has
one member covering it. Differences therefore belong to the subgroup. -/
private theorem coset_differences {ι : Type} {D : W.Obj} (f : W.Hom D G)
    {X : Set (W.Pt G)} (hi : IsIrreducible X) (c : Finset ι) (u : ι → W.Pt G)
    (h : X ⊆ ⋃ a ∈ c, (u a + ·) '' range (W.hom f)) :
    ∀ x ∈ X, ∀ y ∈ X, x - y ∈ range (W.hom f) := by
  obtain ⟨a, _, hh⟩ := dense_piece hi (fun a => (u a + ·) '' range (W.hom f))
    c.finite_toSet (h.trans subset_closure)
  rw [(closed_translate W _ (range_closed W f)).closure_eq] at hh
  intro x hx y hy
  obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := hh hx
  obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hh hy
  exact ⟨v - w, by simp only [map_sub, add_sub_add_left_eq_sub]⟩

/-- The identity component of the inverse image of a connected subgroup
maps onto it. For a translate, all differences of points of the given
irreducible subset lie in that same component. -/
private theorem pull_component {Q H : W.Obj} (ρ : W.Hom G Q)
    (hr : Function.Surjective (W.hom ρ)) (ι : W.Hom H Q) (hi : W.IsImmersion ι)
    {X : Set (W.Pt G)} (hX : IsIrreducible X) (a : W.Pt Q)
    (ha : W.hom ρ '' X ⊆ (a + ·) '' range (W.hom ι)) :
    ∃ (D : W.Obj) (j : W.Hom D G) (g : W.Hom D H),
      W.IsImmersion j ∧ Function.Surjective (W.hom g) ∧
      (∀ z, W.hom ι (W.hom g z) = W.hom ρ (W.hom j z)) ∧
      ∀ x ∈ X, ∀ y ∈ X, x - y ∈ range (W.hom j) := by
  let B := (W.hom ι).range.comap (W.hom ρ)
  have hB : IsClosed (B : Set (W.Pt G)) :=
    (range_closed W ι).preimage (W.continuous_hom ρ)
  obtain ⟨D, j, c, hj, hb, hc⟩ := W.exists_identityComponent G B hB
  let f := W.comp j ρ
  have hf (z) : W.hom f z = W.hom ρ (W.hom j z) := by
    simp only [f, W.hom_comp, AddMonoidHom.comp_apply]
  have hsub : range (W.hom f) ⊆ range (W.hom ι) := by
    rintro _ ⟨z, rfl⟩
    rw [hf]
    exact hb (mem_range_self z)
  obtain ⟨g, hg⟩ := W.exists_factor ι f hi hsub
  refine ⟨D, j, g, hj, ?_, fun z => (hg z).trans (hf z), ?_⟩
  · have hir : IsIrreducible (range (W.hom ι)) := by
      let _ := W.irreducibleSpace H
      rw [← image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ (W.continuous_hom ι).continuousOn
    have hcover : range (W.hom ι) ⊆ ⋃ t ∈ c, (W.hom ρ t + ·) '' range (W.hom f) := by
      intro y hy
      obtain ⟨x, rfl⟩ := hr y
      obtain ⟨t, ht, _, ⟨z, rfl⟩, he⟩ := mem_iUnion₂.mp (hc (show x ∈ B from hy))
      refine mem_iUnion₂.mpr ⟨t, ht, _, mem_range_self z, ?_⟩
      change W.hom ρ t + W.hom f z = W.hom ρ x
      rw [hf, ← map_add, show t + W.hom j z = x from he]
    intro y
    obtain ⟨z, hz⟩ := coset_differences W f hir c (W.hom ρ) hcover _ (mem_range_self y)
      0 ⟨0, map_zero _⟩
    exact ⟨z, W.injective_of_isImmersion ι hi ((hg z).trans (by simpa using hz))⟩
  · obtain ⟨b, rfl⟩ := hr a
    apply coset_differences W j hX c (b + ·)
    intro x hx
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := ha (mem_image_of_mem (W.hom ρ) hx)
    have hxb : x - b ∈ B := by
      refine ⟨v, ?_⟩
      rw [map_sub, ← show W.hom ρ b + W.hom ι v = W.hom ρ x from hv, add_sub_cancel_left]
    obtain ⟨t, ht, w, hw, he⟩ := mem_iUnion₂.mp (hc hxb)
    refine mem_iUnion₂.mpr ⟨t, ht, w, hw, ?_⟩
    change b + t + w = x
    rw [add_assoc, show t + w = x-b from he, add_sub_cancel]

private theorem lift_special {Q : W.Obj} (ρ : W.Hom G Q)
    (hr : Function.Surjective (W.hom ρ)) {X : Set (W.Pt G)}
    (hi : IsIrreducible X) (hsat : W.hom ρ ⁻¹' (W.hom ρ '' X) = X)
    (hs : W.IsSpecial (W.hom ρ '' X)) : W.IsSpecial X := by
  obtain ⟨a, H, H₀, ι, π, X₀, hι, hπ, hconst, hx₀, he⟩ := hs
  have ha : W.hom ρ '' X ⊆ (a + ·) '' range (W.hom ι) := by
    rw [he]
    exact image_mono (image_subset_range _ _)
  obtain ⟨D, j, g, hj, hg, hfac, hdiff⟩ := pull_component W ρ hr ι hι hi a ha
  obtain ⟨x, hx⟩ := hi.nonempty
  obtain ⟨_, ⟨w, _, rfl⟩, hw⟩ := he.subset (mem_image_of_mem (W.hom ρ) hx)
  obtain ⟨v, rfl⟩ := hg w
  let b := x - W.hom j v
  have hb : W.hom ρ b = a := by
    unfold b
    rw [map_sub, ← hfac, ← show a + W.hom ι (W.hom g v) = W.hom ρ x from hw, add_sub_cancel_right]
  refine ⟨b, D, H₀, j, W.comp g π, X₀, hj, ?_, hconst, hx₀, ?_⟩
  · rw [W.hom_comp]
    exact hπ.comp hg
  ext y
  constructor
  · intro hy
    obtain ⟨u, hu⟩ := hdiff y hy x hx
    have hv : b + W.hom j (u+v) = y := by
      unfold b
      rw [map_add, hu, add_comm (y-x), ← add_assoc, sub_add_cancel, add_sub_cancel]
    obtain ⟨_, ⟨z, hz, rfl⟩, hez⟩ := he.subset (mem_image_of_mem (W.hom ρ) hy)
    have he' : W.hom g (u+v) = z := by
      apply W.injective_of_isImmersion ι hι
      apply add_left_cancel (a := a)
      rw [hfac, ← hb, ← map_add, hv, hb]
      exact hez.symm
    refine ⟨_, ⟨u+v, ?_, rfl⟩, hv⟩
    rw [mem_preimage, W.hom_comp, AddMonoidHom.comp_apply, he']
    exact hz
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    apply hsat.subset
    rw [mem_preimage, he, map_add, hb, ← hfac]
    rw [mem_preimage, W.hom_comp, AddMonoidHom.comp_apply] at hz
    exact ⟨_, ⟨W.hom g z, hz, rfl⟩, rfl⟩

open scoped ENat in
private theorem by_dimension (hW : W.Cited) (Ar : W.Arith)
    (hprop61 : ∀ (G : W.Obj), W.InClass G → ∀ (K₀ : Subfield L), SubfieldFG K₀ →
      Ar.DefOver K₀ G → ∀ (Γ : AddSubgroup (W.Pt G)), FiniteRank Γ →
      Γ ≤ Ar.Rat (perfSub K₀) G → ∀ (X : Set (W.Pt G)), X ∈ Ar.ClosedOver K₀ G →
      IsIrreducible X → X ⊆ closure (X ∩ Γ) → W.IsSpecial X)
    (h7 : W.CitedSec7 Ar) (hg : W.GeomSec7) (n : WithBot ℕ∞) :
    ∀ (G : W.Obj), W.InClass G → ∀ (Γ : AddSubgroup (W.Pt G)), FiniteRank Γ →
      ∀ X : Set (W.Pt G), IsClosed X → IsIrreducible X → X ⊆ closure (X ∩ Γ) →
        topologicalKrullDim X = n → W.IsSpecial X := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    intro G hG Γ hΓ X hx hi hd hdim
    let Q := W.stabQuotObj G X
    let ρ : W.Hom G Q := W.stabQuot G X
    have hr : Function.Surjective (W.hom ρ) := W.stabQuot_surjective G X hx
    obtain ⟨hsat, hc, hf⟩ := quotient_trace W ρ hr X hx (W.mem_ker_stabQuot G X hx)
    have hQ := lemma_7_1_proof W hG ρ hr
    have hcont := W.continuous_hom ρ
    have hi' := hi.image (W.hom ρ) hcont.continuousOn
    have hd' : W.hom ρ '' X ⊆ closure (W.hom ρ '' X ∩ Γ.map (W.hom ρ)) := by
      refine (image_mono hd).trans ((image_closure_subset_closure_image hcont).trans
        (closure_mono ?_))
      rintro _ ⟨x, ⟨hx, hxΓ⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hx, x, hxΓ, rfl⟩
    have hle : topologicalKrullDim (W.hom ρ '' X) ≤ n := by
      have h := hg.krullDim_closure_image_le G Q ρ X hx
      rwa [hc.closure_eq, hdim] at h
    -- The quotient can have the same dimension. It already has trivial
    -- stabilizer, so we recurse only on its smaller sets of centres.
    apply lift_special W ρ hr hi hsat
    apply trivial_case W hW Ar hprop61 h7 hg hQ _ (finiteRank_image hΓ _) _ hc hi' hd' hf
    intro H hH Δ hΔ Z hz hzi hdz hlt
    exact ih _ (hlt.trans_le hle) H hH Δ hΔ Z hz hzi hdz rfl

end Descent

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]

public theorem theorem_A_of_prop61 (W : SAWorld p L) (hW : W.Cited) (Ar : W.Arith)
    (hprop61 : ∀ (G : W.Obj), W.InClass G → ∀ (K₀ : Subfield L), SubfieldFG K₀ →
      Ar.DefOver K₀ G → ∀ (Γ : AddSubgroup (W.Pt G)), FiniteRank Γ →
      Γ ≤ Ar.Rat (perfSub K₀) G → ∀ (X : Set (W.Pt G)), X ∈ Ar.ClosedOver K₀ G →
      IsIrreducible X → X ⊆ closure (X ∩ Γ) → W.IsSpecial X)
    (h7 : W.CitedSec7 Ar) (hg : W.GeomSec7) (G : W.Obj)
    (hG : W.InClass G) (Γ : AddSubgroup (W.Pt G)) (hΓ : FiniteRank Γ) (X : Set (W.Pt G))
    (hX : IsClosed X) (hXi : IsIrreducible X) (hd : X ⊆ closure (X ∩ Γ)) : W.IsSpecial X := by
  exact Descent.by_dimension W hW Ar hprop61 h7 hg _ G hG Γ hΓ X hX hXi hd rfl

public theorem theorem_A_proof (W : SAWorld p L) (hW : W.Cited) (Ar : W.Arith)
    (hloc : W.CitedLocal Ar) (h7 : W.CitedSec7 Ar) (hg : W.GeomSec7) (G : W.Obj)
    (hG : W.InClass G) (Γ : AddSubgroup (W.Pt G)) (hΓ : FiniteRank Γ) (X : Set (W.Pt G))
    (hX : IsClosed X) (hXi : IsIrreducible X) (hd : X ⊆ closure (X ∩ Γ)) : W.IsSpecial X :=
  theorem_A_of_prop61 W hW Ar (prop_6_1_proof W hW Ar hloc) h7 hg G hG Γ hΓ X hX hXi hd

end OrdinaryML
