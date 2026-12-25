-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.World
public import OrdinaryML.Proofs.Constant

/-!
# Specialness bridges and complements (proof of Lemmas 5.1 and 7.1)

These are the paper's own arguments, proved from the standard fields of `SAWorld` and the cited
results in their sources' terms (`Cited.manin_mumford` = [PR Thm. 3.6(b)],
`Cited.zSpecial_of_dense_invariant` = [Z Thm. 3.10]). They keep the names and statements of the
earlier draft's fields, so `hW.special_iff_denseTorsion` etc. still work.

* `special_iff_denseTorsion` (Lemma 5.1(a)). (⇒, proof of Lemma 5.1 ¶1): constant subvarieties
  have dense torsion; torsion lifts densely in fibers (divisibility, density of torsion in closed
  subgroups); surjections are open. (⇐, ¶2): [PR 3.6(b)] with `B` the identity component of the
  stabilizer (`exists_identityComponent`, `exists_quotient`), then `image_constant_eq_preimage`,
  the irreducible preimage (`isIrreducible_preimage`), `exists_factor`, saturation of `X`.
* `special_closure_image`, `special_closure_add`: through dense torsion
  (`image2_add_subset_closure`, `isIrreducible_image2_add`).
* `special_of_closure_image` (finite kernel): `isClosedMap_of_finite_ker`,
  `image_ne_image_of_finite_ker`; points mapping to torsion are torsion.
* `zSpecial_iff_special`: (⇒) lift dense torsion through the stabilizer quotient; (⇐) [PR 3.6(b)]
  then compose with `G/B → G/Stab` (universal property of `exists_quotient`).
* `special_of_dense_invariant`: [Z Thm. 3.10] and `zSpecial_iff_special`.
* `exists_constant_complement`: pull `B` back along `exists_isogeny_from_torus_abelian`, take the
  complement there (`exists_constant_complement_torus_abelian`), push forward (`exists_image`,
  `isConstant_of_isImmersion` for the image, a semiabelian subvariety of `C`).

The helper lemmas below (prefix `bridges_`) are private to this file.
-/

open Polynomial

namespace OrdinaryML.SAWorld

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]

/-! ### Pure group theory -/

/-- Elements of a finite subgroup have finite order. -/
theorem bridges_isOfFinAddOrder_of_mem_finite {A : Type*} [AddCommGroup A] {K : AddSubgroup A}
    (hK : (K : Set A).Finite) {x : A} (hx : x ∈ K) : IsOfFinAddOrder x := by
  have : Finite K := hK.to_subtype
  exact K.subtype.isOfFinAddOrder (isOfFinAddOrder_of_finite (⟨x, hx⟩ : K))

/-- A point mapping to a torsion point under a homomorphism with finite kernel is torsion. -/
theorem bridges_isOfFinAddOrder_of_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : (f.ker : Set A).Finite) {x : A} (hx : IsOfFinAddOrder (f x)) :
    IsOfFinAddOrder x := by
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hx
  have hmem : n • x ∈ f.ker := by rw [AddMonoidHom.mem_ker, map_nsmul, hnx]
  obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1
    (bridges_isOfFinAddOrder_of_mem_finite hf hmem)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n * m, Nat.mul_pos hn hm, by rw [mul_nsmul, hmx]⟩

/-- The preimage of a finite set under a homomorphism with finite kernel is finite. -/
theorem bridges_finite_preimage {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : (f.ker : Set A).Finite) {s : Set B} (hs : s.Finite) : (f ⁻¹' s).Finite := by
  refine hs.preimage' fun b _ => ?_
  rcases (f ⁻¹' {b}).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h]; exact Set.finite_empty
  · refine (hf.image (x₀ + ·)).subset fun x hx => ⟨-x₀ + x, ?_, by simp⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hx₀
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, map_neg, hx, hx₀, neg_add_cancel]

/-- If every element of the kernel of `φ` stabilizes `X`, then `X` is saturated for `φ`. -/
theorem bridges_mem_of_map_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    (X : Set A) (hφ : ∀ g, φ g = 0 → (g + ·) '' X = X) {g x : A} (hx : x ∈ X)
    (hgx : φ g = φ x) : g ∈ X := by
  have hst := hφ (g - x) (by rw [map_sub, hgx, sub_self])
  have hmem : g ∈ (g - x + ·) '' X := ⟨x, hx, sub_add_cancel g x⟩
  rwa [hst] at hmem

theorem bridges_image_add_add {A : Type*} [AddCommGroup A] (a b : A) (X : Set A) :
    (b + ·) '' ((a + ·) '' X) = (b + a + ·) '' X := by
  rw [Set.image_image]; simp only [add_assoc]

theorem bridges_image_neg_add {A : Type*} [AddCommGroup A] (a : A) (X : Set A) :
    (-a + ·) '' ((a + ·) '' X) = X := by
  rw [Set.image_image]; simp

/-- The stabilizer of a translate is the stabilizer. -/
theorem bridges_stab_translate {A : Type*} [AddCommGroup A] (X : Set A) (a g : A) :
    (g + ·) '' ((a + ·) '' X) = (a + ·) '' X ↔ (g + ·) '' X = X := by
  have h : (g + ·) '' ((a + ·) '' X) = (a + ·) '' ((g + ·) '' X) := by
    rw [bridges_image_add_add, bridges_image_add_add, add_comm]
  rw [h, Set.image_eq_image (add_right_injective a)]

/-! ### Translations, closures and dense torsion -/

section Helpers

variable {W : SAWorld p L}

theorem bridges_exists_transl {G : W.Obj} (a : W.Pt G) :
    ∃ e : W.Pt G ≃ₜ W.Pt G, ⇑e = (a + ·) :=
  ⟨{ toFun := (a + ·), invFun := (-a + ·), left_inv := fun x => neg_add_cancel_left a x,
      right_inv := fun x => add_neg_cancel_left a x,
      continuous_toFun := W.continuous_add_left G a,
      continuous_invFun := W.continuous_add_left G (-a) }, rfl⟩

theorem bridges_closure_image_add {G : W.Obj} (a : W.Pt G) (X : Set (W.Pt G)) :
    closure ((a + ·) '' X) = (a + ·) '' closure X := by
  obtain ⟨e, he⟩ := bridges_exists_transl a
  rw [← he]; exact (e.image_closure X).symm

theorem bridges_isClosed_image_add {G : W.Obj} (a : W.Pt G) {X : Set (W.Pt G)}
    (hX : IsClosed X) : IsClosed ((a + ·) '' X) := by
  obtain ⟨e, he⟩ := bridges_exists_transl a
  rw [← he]; exact e.isClosed_image.2 hX

theorem bridges_dt_image {G H : W.Obj} (f : W.Hom G H) {Y : Set (W.Pt G)}
    (hY : Y ⊆ closure (Y ∩ {x | IsOfFinAddOrder x})) :
    W.hom f '' Y ⊆ closure (W.hom f '' Y ∩ {x | IsOfFinAddOrder x}) := by
  rintro _ ⟨y, hy, rfl⟩
  exact map_mem_closure (W.continuous_hom f) (hY hy)
    (fun x hx => ⟨⟨x, hx.1, rfl⟩, (W.hom f).isOfFinAddOrder hx.2⟩)

theorem bridges_dt_add_torsion {G : W.Obj} {Y : Set (W.Pt G)}
    (hY : Y ⊆ closure (Y ∩ {x | IsOfFinAddOrder x})) {t : W.Pt G} (ht : IsOfFinAddOrder t) :
    (t + ·) '' Y ⊆ closure ((t + ·) '' Y ∩ {x | IsOfFinAddOrder x}) := by
  rintro _ ⟨y, hy, rfl⟩
  exact map_mem_closure (W.continuous_add_left G t) (hY hy)
    (fun x hx => ⟨⟨x, hx.1, rfl⟩, IsOfFinAddOrder.add ht hx.2⟩)

theorem bridges_dt_closure {G : W.Obj} {Y : Set (W.Pt G)}
    (hY : Y ⊆ closure (Y ∩ {x | IsOfFinAddOrder x})) :
    closure Y ⊆ closure (closure Y ∩ {x | IsOfFinAddOrder x}) :=
  (closure_minimal hY isClosed_closure).trans
    (closure_mono (Set.inter_subset_inter_left _ subset_closure))

/-- (H1) Torsion lifts densely in fibers: if `f o` is torsion, then `o` lies in the closure of
the torsion points of its fiber. -/
theorem bridges_mem_closure_fiber {G H : W.Obj} (f : W.Hom G H) (o : W.Pt G)
    (hfo : IsOfFinAddOrder (W.hom f o)) :
    o ∈ closure {x | W.hom f x = W.hom f o ∧ IsOfFinAddOrder x} := by
  have := W.t1Space H
  have hKc : IsClosed ((W.hom f).ker : Set (W.Pt G)) := by
    rw [AddMonoidHom.coe_ker]; exact isClosed_singleton.preimage (W.continuous_hom f)
  obtain ⟨n, hn, hno⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hfo
  have hw : n • o ∈ (W.hom f).ker := by rw [AddMonoidHom.mem_ker, map_nsmul, hno]
  obtain ⟨Hk, ιk, c, -, hRK, hKcov⟩ := W.exists_identityComponent G _ hKc
  -- the image of the kernel in `G ⧸ R` is finite, so `n • o` has finite order modulo `R`
  have hfin : (((W.hom f).ker.map (QuotientAddGroup.mk' (W.hom ιk).range) :
      AddSubgroup (W.Pt G ⧸ (W.hom ιk).range)) : Set (W.Pt G ⧸ (W.hom ιk).range)).Finite := by
    refine ((c.finite_toSet).image (QuotientAddGroup.mk' (W.hom ιk).range)).subset ?_
    intro q hq
    rw [SetLike.mem_coe, AddSubgroup.mem_map] at hq
    obtain ⟨k, hk, rfl⟩ := hq
    obtain ⟨x, hx, r, ⟨y, rfl⟩, rfl⟩ := Set.mem_iUnion₂.1 (hKcov hk)
    exact ⟨x, hx, (QuotientAddGroup.mk'_eq_mk' _).2
      ⟨W.hom ιk y, AddMonoidHom.mem_range.2 ⟨y, rfl⟩, rfl⟩⟩
  obtain ⟨e, he, hew⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1
    (bridges_isOfFinAddOrder_of_mem_finite hfin (AddSubgroup.mem_map_of_mem _ hw))
  rw [← map_nsmul, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk'] at hew
  obtain ⟨r, hr⟩ := AddMonoidHom.mem_range.1 hew
  obtain ⟨y, hy⟩ := W.divisible Hk r (n * e) (Nat.mul_pos hn he).ne'
  have hz₀ : (n * e) • W.hom ιk y = (n * e) • o := by
    rw [← map_nsmul, hy, hr, mul_nsmul]
  have hz₀K : W.hom ιk y ∈ (W.hom f).ker := hRK ⟨y, rfl⟩
  have ht : IsOfFinAddOrder (o - W.hom ιk y) := isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n * e, Nat.mul_pos hn he, by rw [smul_sub, hz₀, sub_self]⟩
  have hft : W.hom f (o - W.hom ιk y) = W.hom f o := by
    rw [map_sub, (AddMonoidHom.mem_ker).1 hz₀K, sub_zero]
  have hmem := map_mem_closure (W.continuous_add_left G (o - W.hom ιk y))
    (W.subset_closure_torsion_of_closed_subgroup G _ hKc hz₀K)
    (t := {x | W.hom f x = W.hom f o ∧ IsOfFinAddOrder x})
    (fun x hx => ⟨by rw [map_add, (AddMonoidHom.mem_ker).1 hx.1, add_zero, hft],
      IsOfFinAddOrder.add ht hx.2⟩)
  simpa using hmem

/-- (H2) Dense torsion lifts along surjections. -/
theorem bridges_dt_preimage {G H : W.Obj} (f : W.Hom G H) (hf : Function.Surjective (W.hom f))
    {Y : Set (W.Pt H)} (hY : Y ⊆ closure (Y ∩ {x | IsOfFinAddOrder x})) :
    W.hom f ⁻¹' Y ⊆ closure (W.hom f ⁻¹' Y ∩ {x | IsOfFinAddOrder x}) := by
  intro x hx
  rw [mem_closure_iff]
  intro O hO hxO
  have hfO : IsOpen (W.hom f '' O) := W.isOpenMap_of_surjective f hf O hO
  obtain ⟨_, ⟨o, hoO, rfl⟩, hyY, hyT⟩ := (mem_closure_iff.1 (hY hx)) _ hfO ⟨x, hxO, rfl⟩
  obtain ⟨t, htO, hft, htT⟩ := (mem_closure_iff.1 (bridges_mem_closure_fiber f o hyT)) O hO hoO
  refine ⟨t, htO, ?_, htT⟩
  show W.hom f t ∈ Y
  rw [hft]; exact hyY

/-- The translation stabilizer of a closed set is a closed subgroup. -/
theorem bridges_exists_stab {G : W.Obj} (X : Set (W.Pt G)) (hX : IsClosed X) :
    ∃ S : AddSubgroup (W.Pt G), IsClosed (S : Set (W.Pt G)) ∧
      ∀ g, g ∈ S ↔ (g + ·) '' X = X := by
  have hiff : ∀ g : W.Pt G,
      (g + ·) '' X = X ↔ (∀ x ∈ X, g + x ∈ X) ∧ ∀ x ∈ X, -g + x ∈ X := by
    intro g
    constructor
    · intro hg
      refine ⟨fun x hx => by rw [← hg]; exact ⟨x, hx, rfl⟩, fun x hx => ?_⟩
      rw [← hg] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simpa using hy
    · rintro ⟨h1, h2⟩
      exact Set.Subset.antisymm (Set.image_subset_iff.2 h1)
        fun x hx => ⟨-g + x, h2 x hx, by simp⟩
  have hc : IsClosed {g : W.Pt G | ∀ x ∈ X, g + x ∈ X} := by
    have : {g : W.Pt G | ∀ x ∈ X, g + x ∈ X} = ⋂ x ∈ X, (x + ·) ⁻¹' X := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      exact forall₂_congr fun x _ => by rw [add_comm]
    rw [this]
    exact isClosed_biInter fun x _ => hX.preimage (W.continuous_add_left G x)
  refine ⟨
    { carrier := {g | (g + ·) '' X = X}
      add_mem' := fun {g h} hg hh => by
        show (g + h + ·) '' X = X
        rw [← bridges_image_add_add, hh, hg]
      zero_mem' := by
        show ((0 : W.Pt G) + ·) '' X = X
        simp
      neg_mem' := fun {g} hg => by
        show (-g + ·) '' X = X
        conv_lhs => rw [← hg]
        exact bridges_image_neg_add g X }, ?_, fun g => Iff.rfl⟩
  · show IsClosed {g | (g + ·) '' X = X}
    simp_rw [hiff]
    rw [Set.ofPred_and]
    exact hc.inter (hc.preimage (W.continuous_neg G))

/-- The setup of [PR Thm. 3.6(b)]: identity component `B` of the stabilizer, quotient
`ρ : G → G/B`, and the conclusion `ρ X = ā + h X''`. -/
theorem bridges_mm_package (hW : W.Cited) {G : W.Obj} (X : Set (W.Pt G)) (hX : IsClosed X)
    (hXi : IsIrreducible X) (hXt : X ⊆ closure (X ∩ {x | IsOfFinAddOrder x})) :
    ∃ (Q : W.Obj) (ρ : W.Hom G Q) (c : Finset (W.Pt G)) (A' : W.Obj) (h : W.Hom A' Q)
      (X'' : Set (W.Pt A')) (ā : W.Pt Q),
      Function.Surjective (W.hom ρ) ∧ IsIrreducible ((W.hom ρ).ker : Set (W.Pt G)) ∧
      (∀ g, W.hom ρ g = 0 → (g + ·) '' X = X) ∧
      (∀ g, (g + ·) '' X = X → ∃ x ∈ c, W.hom ρ g = W.hom ρ x) ∧
      (∀ H (f : W.Hom G H), (∀ g, (g + ·) '' X = X → W.hom f g = 0) →
        ∃ κ : W.Hom Q H, ∀ x, W.hom κ (W.hom ρ x) = W.hom f x) ∧
      W.IsConstant A' ∧ (W.hom h).ker.carrier.Finite ∧ X'' ∈ W.ConstClosed A' ∧
      W.hom ρ '' X = (ā + ·) '' (W.hom h '' X'') := by
  obtain ⟨S, hSc, hS⟩ := bridges_exists_stab X hX
  obtain ⟨Hb, ιB, c, hιB, hBS, hScov⟩ := W.exists_identityComponent G S hSc
  have hBc : IsClosed ((W.hom ιB).range : Set (W.Pt G)) := by
    rw [AddMonoidHom.coe_range]
    exact (W.isClosedEmbedding_of_isImmersion ιB hιB).isClosed_range
  obtain ⟨Q, ρ, hρs, hρk, hρu⟩ := W.exists_quotient G _ hBc
  have hker : ((W.hom ρ).ker : Set (W.Pt G)) = Set.range (W.hom ιB) := by
    rw [hρk, AddMonoidHom.coe_range]
  obtain ⟨A', h, X'', ā, hA', hhk, hX'', hρX⟩ := hW.manin_mumford G X hX hXi hXt Hb ιB c hιB
    (fun b hb => (hS b).1 (hBS hb)) (fun g hg => hScov ((hS g).2 hg)) Q ρ hρs hker
    (fun H f hf => hρu H f (by rw [← hρk]; exact hf))
  refine ⟨Q, ρ, c, A', h, X'', ā, hρs, ?_, ?_, ?_, ?_, hA', hhk, hX'', hρX⟩
  · rw [hker, ← Set.image_univ]
    have := W.irreducibleSpace Hb
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (W.continuous_hom ιB).continuousOn
  · intro g hg
    have hg' : g ∈ ((W.hom ρ).ker : Set (W.Pt G)) := (AddMonoidHom.mem_ker).2 hg
    rw [hker] at hg'
    exact (hS g).1 (hBS hg')
  · intro g hg
    obtain ⟨x, hx, r, ⟨y, rfl⟩, rfl⟩ := Set.mem_iUnion₂.1 (hScov ((hS g).2 hg))
    refine ⟨x, hx, ?_⟩
    have hy : W.hom ιB y ∈ (W.hom ρ).ker := by
      rw [hρk]; exact AddMonoidHom.mem_range.2 ⟨y, rfl⟩
    show W.hom ρ (x + W.hom ιB y) = W.hom ρ x
    rw [map_add, (AddMonoidHom.mem_ker).1 hy, add_zero]
  · intro H f hf
    exact hρu H f fun b hb => by
      obtain ⟨y, rfl⟩ := AddMonoidHom.mem_range.1 hb
      exact (AddMonoidHom.mem_ker).2 (hf _ ((hS _).1 (hBS ⟨y, rfl⟩)))

/-- (⇐ of Lemma 5.1(a), core) A closed irreducible set with dense torsion is special. -/
theorem bridges_special_of_dt (hW : W.Cited) {G : W.Obj} (X : Set (W.Pt G)) (hX : IsClosed X)
    (hXi : IsIrreducible X) (hXt : X ⊆ closure (X ∩ {x | IsOfFinAddOrder x})) :
    W.IsSpecial X := by
  obtain ⟨Q, ρ, -, A', h, X'', ā, hρs, hρirr, hρstab, -, -, hA', hhk, hX'', hρX⟩ :=
    bridges_mm_package hW X hX hXi hXt
  obtain ⟨U, H₀, ιU, π, hιU, -, hH₀, hπs, hY⟩ := W.image_constant_eq_preimage h hA' hhk
  obtain ⟨Y₀, hY₀, hhY⟩ := hY X'' hX''
  have hιUinj := W.injective_of_isImmersion ιU hιU
  -- `S' = ρ⁻¹(U)` is a closed irreducible subgroup
  obtain ⟨S', hS'set⟩ : ∃ S' : AddSubgroup (W.Pt G),
      (S' : Set (W.Pt G)) = W.hom ρ ⁻¹' Set.range (W.hom ιU) :=
    ⟨(W.hom ιU).range.comap (W.hom ρ), by ext; simp⟩
  have hS'c : IsClosed (S' : Set (W.Pt G)) := by
    rw [hS'set]
    exact (W.isClosedEmbedding_of_isImmersion ιU hιU).isClosed_range.preimage
      (W.continuous_hom ρ)
  have hS'irr : IsIrreducible (S' : Set (W.Pt G)) := by
    rw [hS'set]; exact W.isIrreducible_preimage ρ ιU hρs hρirr hιU
  obtain ⟨Hs, ι, c', hι, hιS', hS'cov⟩ := W.exists_identityComponent G S' hS'c
  -- irreducible, so `S'` is its identity component
  have hS'ι : (S' : Set (W.Pt G)) ⊆ Set.range (W.hom ι) := by
    classical
    have hRc : IsClosed (Set.range (W.hom ι)) :=
      (W.isClosedEmbedding_of_isImmersion ι hι).isClosed_range
    obtain ⟨z, hz, hS'z⟩ := isIrreducible_iff_sUnion_isClosed.1 hS'irr
      (c'.image fun x => (x + ·) '' Set.range (W.hom ι))
      (by
        intro z hz
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
        exact bridges_isClosed_image_add x hRc)
      (by
        intro g hg
        obtain ⟨x, hx, hgx⟩ := Set.mem_iUnion₂.1 (hS'cov hg)
        exact Set.mem_sUnion.2 ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx), hgx⟩)
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨_, ⟨y₀, rfl⟩, hx0⟩ := hS'z S'.zero_mem
    have hx0' : x = -W.hom ι y₀ := eq_neg_of_add_eq_zero_left hx0
    intro g hg
    obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := hS'z hg
    refine ⟨y - y₀, ?_⟩
    show W.hom ι (y - y₀) = x + W.hom ι y
    rw [map_sub, hx0']; abel
  have hS'eq : ∀ g, W.hom ρ g ∈ Set.range (W.hom ιU) ↔ g ∈ Set.range (W.hom ι) := by
    intro g
    have : (S' : Set (W.Pt G)) = Set.range (W.hom ι) := Set.Subset.antisymm hS'ι hιS'
    rw [← this, hS'set]; rfl
  obtain ⟨φ, hφ⟩ := W.exists_factor ιU (W.comp ι ρ) hιU (by
    rintro _ ⟨y, rfl⟩
    rw [W.hom_comp]
    exact (hS'eq _).2 ⟨y, rfl⟩)
  have hφ' : ∀ y, W.hom ιU (W.hom φ y) = W.hom ρ (W.hom ι y) := by
    intro y; rw [hφ, W.hom_comp]; rfl
  obtain ⟨a₀, ha₀⟩ := hρs ā
  refine ⟨a₀, Hs, H₀, ι, W.comp φ π, Y₀, hι, ?_, hH₀, hY₀, ?_⟩
  · intro z
    obtain ⟨u, rfl⟩ := hπs z
    obtain ⟨g, hg⟩ := hρs (W.hom ιU u)
    obtain ⟨y, rfl⟩ := (hS'eq g).1 ⟨u, hg.symm⟩
    refine ⟨y, ?_⟩
    rw [W.hom_comp]
    show W.hom π (W.hom φ y) = W.hom π u
    rw [hιUinj (by rw [hφ', hg] : W.hom ιU (W.hom φ y) = W.hom ιU u)]
  · ext g
    constructor
    · intro hg
      have hmem : W.hom ρ g ∈ W.hom ρ '' X := ⟨g, hg, rfl⟩
      rw [hρX, hhY] at hmem
      obtain ⟨_, ⟨u, hu, rfl⟩, hgu⟩ := hmem
      have hgu' : ā + W.hom ιU u = W.hom ρ g := hgu
      obtain ⟨y, hy⟩ := (hS'eq (g - a₀)).1 ⟨u, by rw [map_sub, ← hgu', ha₀]; abel⟩
      have hφy : W.hom φ y = u := hιUinj (by rw [hφ', hy, map_sub, ← hgu', ha₀]; abel)
      refine ⟨W.hom ι y, ⟨y, ?_, rfl⟩, ?_⟩
      · show W.hom (W.comp φ π) y ∈ Y₀
        rw [W.hom_comp]
        show W.hom π (W.hom φ y) ∈ Y₀
        rw [hφy]; exact hu
      · show a₀ + W.hom ι y = g
        rw [hy]; abel
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy' : W.hom π (W.hom φ y) ∈ Y₀ := by
        have := hy
        rw [Set.mem_preimage, W.hom_comp] at this
        exact this
      have hmem : W.hom ρ (a₀ + W.hom ι y) ∈ W.hom ρ '' X := by
        rw [hρX, hhY]
        refine ⟨W.hom ιU (W.hom φ y), ⟨W.hom φ y, hy', rfl⟩, ?_⟩
        show ā + W.hom ιU (W.hom φ y) = W.hom ρ (a₀ + W.hom ι y)
        rw [map_add, ha₀, hφ']
      obtain ⟨x, hx, hxe⟩ := hmem
      exact bridges_mem_of_map_eq (W.hom ρ) X hρstab hx hxe.symm

/-- (⇒ of Lemma 5.1(a)) A special set has a translate with dense torsion. -/
theorem bridges_htt_of_special {G : W.Obj} {X : Set (W.Pt G)} (hX : W.IsSpecial X) :
    W.HasDenseTorsionTranslate X := by
  obtain ⟨a, H, H₀, ι, π, X₀, -, hπ, hH₀, hX₀, rfl⟩ := hX
  refine ⟨-a, ?_⟩
  rw [bridges_image_neg_add]
  exact bridges_dt_image ι
    (bridges_dt_preimage π hπ (W.subset_closure_torsion_of_constClosed H₀ hH₀ X₀ hX₀))

theorem bridges_special_translate {G : W.Obj} {X : Set (W.Pt G)} (hX : W.IsSpecial X)
    (b : W.Pt G) : W.IsSpecial ((b + ·) '' X) := by
  obtain ⟨a, H, H₀, ι, π, X₀, hι, hπ, hH₀, hX₀, rfl⟩ := hX
  exact ⟨b + a, H, H₀, ι, π, X₀, hι, hπ, hH₀, hX₀, bridges_image_add_add a b _⟩

/-- (⇐ of Lemma 5.1(a)) -/
theorem bridges_special_of_htt (hW : W.Cited) {G : W.Obj} {X : Set (W.Pt G)} (hX : IsClosed X)
    (hXi : IsIrreducible X) (h : W.HasDenseTorsionTranslate X) : W.IsSpecial X := by
  obtain ⟨a, ha⟩ := h
  have h1 := bridges_special_of_dt hW _ (bridges_isClosed_image_add a hX)
    (hXi.image _ (W.continuous_add_left G a).continuousOn) ha
  have h2 := bridges_special_translate h1 (-a)
  rwa [bridges_image_neg_add] at h2

end Helpers

/-! ### The bridges -/

public theorem Cited.special_iff_denseTorsion {W : SAWorld p L} (hW : W.Cited) :
    ∀ G (X : Set (W.Pt G)), IsClosed X → IsIrreducible X →
      (W.IsSpecial X ↔ W.HasDenseTorsionTranslate X) := by
  intro G X hX hXi
  exact ⟨bridges_htt_of_special, bridges_special_of_htt hW hX hXi⟩

public theorem Cited.special_closure_add {W : SAWorld p L} (hW : W.Cited) :
    ∀ G (X Y : Set (W.Pt G)), IsClosed X → IsIrreducible X → W.IsSpecial X →
      IsClosed Y → IsIrreducible Y → W.IsSpecial Y →
        W.IsSpecial (closure (Set.image2 (· + ·) X Y)) := by
  intro G X Y _ hXi hXs _ hYi hYs
  obtain ⟨a, ha⟩ := bridges_htt_of_special hXs
  obtain ⟨b, hb⟩ := bridges_htt_of_special hYs
  refine bridges_special_of_htt hW isClosed_closure
    (W.isIrreducible_image2_add G X Y hXi hYi).closure ⟨a + b, ?_⟩
  rw [← bridges_closure_image_add]
  refine bridges_dt_closure ?_
  have key := W.image2_add_subset_closure G _ _ _ _ Set.inter_subset_left Set.inter_subset_left
    ha hb
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  have hmem : a + x + (b + y) ∈ closure (Set.image2 (· + ·)
      ((a + ·) '' X ∩ {x | IsOfFinAddOrder x}) ((b + ·) '' Y ∩ {x | IsOfFinAddOrder x})) :=
    key ⟨a + x, ⟨x, hx, rfl⟩, b + y, ⟨y, hy, rfl⟩, rfl⟩
  show a + b + (x + y) ∈ _
  rw [show a + b + (x + y) = a + x + (b + y) by abel]
  refine closure_mono ?_ hmem
  rintro _ ⟨u, ⟨⟨x', hx', rfl⟩, hu⟩, v, ⟨⟨y', hy', rfl⟩, hv⟩, rfl⟩
  refine ⟨⟨x' + y', ⟨x', hx', y', hy', rfl⟩, ?_⟩, IsOfFinAddOrder.add hu hv⟩
  show a + b + (x' + y') = a + x' + (b + y')
  abel

public theorem Cited.special_closure_image {W : SAWorld p L} (hW : W.Cited) :
    ∀ G H (f : W.Hom G H) (X : Set (W.Pt G)), IsClosed X → IsIrreducible X →
      W.IsSpecial X → W.IsSpecial (closure (W.hom f '' X)) := by
  intro G H f X _ hXi hXs
  obtain ⟨a, ha⟩ := bridges_htt_of_special hXs
  refine bridges_special_of_htt hW isClosed_closure
    (hXi.image _ (W.continuous_hom f).continuousOn).closure ⟨W.hom f a, ?_⟩
  rw [← bridges_closure_image_add]
  refine bridges_dt_closure ?_
  have h1 : (W.hom f a + ·) '' (W.hom f '' X) = W.hom f '' ((a + ·) '' X) := by
    simp only [Set.image_image, map_add]
  rw [h1]
  exact bridges_dt_image f ha

public theorem Cited.special_of_closure_image {W : SAWorld p L} (hW : W.Cited) :
    ∀ G H (f : W.Hom G H) (X : Set (W.Pt G)), IsClosed X →
      IsIrreducible X → (W.hom f).ker.carrier.Finite → W.IsSpecial (closure (W.hom f '' X)) →
        W.IsSpecial X := by
  intro G H f X hX hXi hfk hsp
  have hfc : IsClosed (W.hom f '' X) := W.isClosedMap_of_finite_ker f hfk X hX
  rw [hfc.closure_eq] at hsp
  obtain ⟨b, hb⟩ := bridges_htt_of_special hsp
  -- a torsion point `b + f x₀` of the dense-torsion translate
  have hne : ((b + ·) '' (W.hom f '' X) ∩ {x | IsOfFinAddOrder x}).Nonempty := by
    obtain ⟨x₁, hx₁⟩ := hXi.nonempty
    rw [← closure_nonempty_iff]
    exact ⟨_, hb ⟨W.hom f x₁, ⟨x₁, hx₁, rfl⟩, rfl⟩⟩
  obtain ⟨_, ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩, ht⟩ := hne
  have ht' : IsOfFinAddOrder (b + W.hom f x₀) := ht
  -- `X₁ = X - x₀` has `f X₁ = (b + f X) - (b + f x₀)` with dense torsion
  have hX₁c : IsClosed ((-x₀ + ·) '' X) := bridges_isClosed_image_add _ hX
  have hX₁i : IsIrreducible ((-x₀ + ·) '' X) :=
    hXi.image _ (W.continuous_add_left G _).continuousOn
  have hfX₁ : W.hom f '' ((-x₀ + ·) '' X) =
      (-(b + W.hom f x₀) + ·) '' ((b + ·) '' (W.hom f '' X)) := by
    simp only [Set.image_image]
    exact Set.image_congr fun x _ => by simp only [map_add, map_neg]; abel
  have hdt : W.hom f '' ((-x₀ + ·) '' X) ⊆
      closure (W.hom f '' ((-x₀ + ·) '' X) ∩ {x | IsOfFinAddOrder x}) := by
    rw [hfX₁]; exact bridges_dt_add_torsion hb (IsOfFinAddOrder.neg ht')
  -- `Z = closure (X₁ ∩ tors)` has the same image as `X₁`, hence equals `X₁`
  have hZX : closure ((-x₀ + ·) '' X ∩ {x | IsOfFinAddOrder x}) ⊆ (-x₀ + ·) '' X :=
    closure_minimal Set.inter_subset_left hX₁c
  have hfZc := W.isClosedMap_of_finite_ker f hfk _
    (isClosed_closure (s := (-x₀ + ·) '' X ∩ {x | IsOfFinAddOrder x}))
  have hsub : W.hom f '' ((-x₀ + ·) '' X) ∩ {x | IsOfFinAddOrder x} ⊆
      W.hom f '' closure ((-x₀ + ·) '' X ∩ {x | IsOfFinAddOrder x}) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxt⟩
    exact ⟨x, subset_closure ⟨hx, bridges_isOfFinAddOrder_of_map (W.hom f) hfk hxt⟩, rfl⟩
  have heq : W.hom f '' closure ((-x₀ + ·) '' X ∩ {x | IsOfFinAddOrder x}) =
      W.hom f '' ((-x₀ + ·) '' X) :=
    Set.Subset.antisymm (Set.image_mono hZX) (hdt.trans (closure_minimal hsub hfZc))
  have hZeq : closure ((-x₀ + ·) '' X ∩ {x | IsOfFinAddOrder x}) = (-x₀ + ·) '' X := by
    by_contra hne'
    exact W.image_ne_image_of_finite_ker f hfk _ _ hX₁c hX₁i isClosed_closure hZX hne' heq
  refine bridges_special_of_htt hW hX hXi ⟨-x₀, ?_⟩
  intro z hz
  rw [hZeq]; exact hz

public theorem Cited.zSpecial_iff_special {W : SAWorld p L} (hW : W.Cited) :
    ∀ G (X : Set (W.Pt G)), IsClosed X → IsIrreducible X → (W.IsZSpecial X ↔ W.IsSpecial X) := by
  intro G X hX hXi
  have hσs := W.stabQuot_surjective G X hX
  have hσk := W.mem_ker_stabQuot G X hX
  constructor
  · rintro ⟨-, B, Y, h, a, hB, hY, -, hσX⟩
    obtain ⟨g₀, hg₀⟩ := hσs (-a)
    have hpre : (g₀ + ·) '' X = W.hom (W.stabQuot G X) ⁻¹' (W.hom h '' Y) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hmem : W.hom (W.stabQuot G X) x ∈ W.hom (W.stabQuot G X) '' X := ⟨x, hx, rfl⟩
        rw [hσX] at hmem
        obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hmem
        have hxy' : a + W.hom h y = W.hom (W.stabQuot G X) x := hxy
        refine ⟨y, hy, ?_⟩
        show W.hom h y = W.hom (W.stabQuot G X) (g₀ + x)
        rw [map_add, hg₀, ← hxy']; abel
      · rintro ⟨y, hy, hyz⟩
        have hmem : W.hom (W.stabQuot G X) (z - g₀) ∈ W.hom (W.stabQuot G X) '' X := by
          rw [hσX]
          refine ⟨W.hom h y, ⟨y, hy, rfl⟩, ?_⟩
          show a + W.hom h y = W.hom (W.stabQuot G X) (z - g₀)
          rw [map_sub, hg₀, hyz]; abel
        obtain ⟨x, hx, hxe⟩ := hmem
        refine ⟨z - g₀, bridges_mem_of_map_eq _ X (fun g hg => (hσk g).1 hg) hx hxe.symm, ?_⟩
        show g₀ + (z - g₀) = z
        abel
    have hdt := bridges_dt_preimage (W.stabQuot G X) hσs
      (bridges_dt_image h (W.subset_closure_torsion_of_constClosed B hB Y hY))
    rw [← hpre] at hdt
    exact bridges_special_of_htt hW hX hXi ⟨g₀, hdt⟩
  · intro hsp
    obtain ⟨a, hat⟩ := bridges_htt_of_special hsp
    have hX'c := bridges_isClosed_image_add a hX
    have hX'i : IsIrreducible ((a + ·) '' X) :=
      hXi.image _ (W.continuous_add_left G a).continuousOn
    obtain ⟨Q, ρ, c, A', h, X'', ā, hρs, -, -, hcov, huniv, hA', hhk, hX'', hρX⟩ :=
      bridges_mm_package hW _ hX'c hX'i hat
    obtain ⟨κ, hκ⟩ := huniv _ (W.stabQuot G X) fun g hg =>
      (hσk g).2 ((bridges_stab_translate X a g).1 hg)
    refine ⟨hXi, A', X'', W.comp h κ, W.hom κ ā - W.hom (W.stabQuot G X) a, hA', hX'', ?_, ?_⟩
    · have hκk : ((W.hom κ).ker : Set (W.Pt Q)).Finite := by
        refine (c.finite_toSet.image (W.hom ρ)).subset ?_
        intro q hq
        obtain ⟨g, rfl⟩ := hρs q
        have h0 : W.hom (W.stabQuot G X) g = 0 := by
          rw [← hκ]; exact (AddMonoidHom.mem_ker).1 hq
        obtain ⟨x, hx, hgx⟩ := hcov g ((bridges_stab_translate X a g).2 ((hσk g).1 h0))
        exact ⟨x, hx, hgx.symm⟩
      have hker : ((W.hom (W.comp h κ)).ker : Set (W.Pt A')) =
          W.hom h ⁻¹' ((W.hom κ).ker : Set (W.Pt Q)) := by
        ext y; simp [W.hom_comp]
      show ((W.hom (W.comp h κ)).ker : Set (W.Pt A')).Finite
      rw [hker]
      exact bridges_finite_preimage _ hhk hκk
    · ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hmem : W.hom ρ (a + x) ∈ W.hom ρ '' ((a + ·) '' X) := ⟨a + x, ⟨x, hx, rfl⟩, rfl⟩
        rw [hρX] at hmem
        obtain ⟨_, ⟨y, hy, rfl⟩, hye⟩ := hmem
        have hye' : ā + W.hom h y = W.hom ρ (a + x) := hye
        refine ⟨W.hom (W.comp h κ) y, ⟨y, hy, rfl⟩, ?_⟩
        have h1 : W.hom κ ā + W.hom κ (W.hom h y) =
            W.hom (W.stabQuot G X) a + W.hom (W.stabQuot G X) x := by
          rw [← map_add, hye', hκ, map_add]
        show W.hom κ ā - W.hom (W.stabQuot G X) a + W.hom (W.comp h κ) y =
          W.hom (W.stabQuot G X) x
        rw [W.hom_comp, AddMonoidHom.comp_apply]
        calc W.hom κ ā - W.hom (W.stabQuot G X) a + W.hom κ (W.hom h y)
            = (W.hom κ ā + W.hom κ (W.hom h y)) - W.hom (W.stabQuot G X) a := by abel
          _ = W.hom (W.stabQuot G X) x := by rw [h1]; abel
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have hmem : ā + W.hom h y ∈ W.hom ρ '' ((a + ·) '' X) := by
          rw [hρX]; exact ⟨W.hom h y, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := hmem
        have hxe' : W.hom ρ (a + x) = ā + W.hom h y := hxe
        refine ⟨x, hx, ?_⟩
        have h1 : W.hom (W.stabQuot G X) a + W.hom (W.stabQuot G X) x =
            W.hom κ ā + W.hom κ (W.hom h y) := by
          rw [← map_add, ← hκ, hxe', map_add]
        show W.hom (W.stabQuot G X) x =
          W.hom κ ā - W.hom (W.stabQuot G X) a + W.hom (W.comp h κ) y
        rw [W.hom_comp, AddMonoidHom.comp_apply]
        calc W.hom (W.stabQuot G X) x
            = (W.hom (W.stabQuot G X) a + W.hom (W.stabQuot G X) x) -
                W.hom (W.stabQuot G X) a := by abel
          _ = W.hom κ ā - W.hom (W.stabQuot G X) a + W.hom κ (W.hom h y) := by rw [h1]; abel

public theorem Cited.special_of_dense_invariant {W : SAWorld p L} (hW : W.Cited) :
    ∀ G (S : AddSubgroup (W.Pt G)) (F : S →+ S) (P : ℤ[X]),
      IsGoodPoly P → aeval (show AddMonoid.End S from F) P = 0 → ∀ (X : Set (W.Pt G)),
        IsClosed X → IsIrreducible X → ∀ T : Set S, Subtype.val '' T ⊆ X →
          X ⊆ closure (Subtype.val '' T) → F '' T ⊆ T → W.IsSpecial X := by
  intro G S F P hP hPF X hX hXi T hTX hXT hFT
  exact (hW.zSpecial_iff_special G X hX hXi).1
    (hW.zSpecial_of_dense_invariant G S F P hP hPF X hX hXi T hTX hXT hFT)

public theorem exists_constant_complement (W : SAWorld p L) :
    ∀ C, W.IsConstant C → ∀ B : AddSubgroup (W.Pt C), IsClosed (B : Set (W.Pt C)) →
      ∃ (D : W.Obj) (j : W.Hom D C), W.IsImmersion j ∧ W.IsConstant D ∧
        (∀ c, ∃ b ∈ B, ∃ d, c = b + W.hom j d) ∧
          ((B : Set (W.Pt C)) ∩ Set.range (W.hom j)).Finite := by
  intro C hC B hB
  obtain ⟨T, A, f, hT, hA, hTc, hAc, hfs, -⟩ := W.exists_isogeny_from_torus_abelian C hC
  have hSc : IsClosed ((B.comap (W.hom f) : AddSubgroup (W.Pt (W.prod T A))) :
      Set (W.Pt (W.prod T A))) := hB.preimage (W.continuous_hom f)
  obtain ⟨D'', j'', -, hD'', hcov, hfin⟩ :=
    W.exists_constant_complement_torus_abelian T A hT hA hTc hAc _ hSc
  obtain ⟨U, s, ιU, hιU, hss, hsU⟩ := W.exists_image (W.comp j'' f)
  refine ⟨U, ιU, hιU, W.isConstant_of_isImmersion ιU hιU hC, ?_, ?_⟩
  · intro c
    obtain ⟨z, rfl⟩ := hfs c
    obtain ⟨s₀, hs₀, d, rfl⟩ := hcov z
    refine ⟨W.hom f s₀, hs₀, W.hom s d, ?_⟩
    rw [hsU, W.hom_comp, AddMonoidHom.comp_apply, map_add]
  · refine (hfin.image (W.hom f)).subset ?_
    rintro _ ⟨hb, u, rfl⟩
    obtain ⟨d, rfl⟩ := hss u
    rw [hsU, W.hom_comp, AddMonoidHom.comp_apply] at hb ⊢
    exact ⟨W.hom j'' d, ⟨hb, d, rfl⟩, rfl⟩

end OrdinaryML.SAWorld
