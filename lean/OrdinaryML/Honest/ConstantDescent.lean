-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import OrdinaryML.Honest.TorsionDensity

/-!
# Descent of connected subgroups and finite reduced quotients

A closed subgroup in a constant ambient group is the closure of constant
points, because torsion is dense and every torsion point is constant.
For the quotient it matters that the kernel is taken with reduced structure:
the universal property on geometric points identifies the given target
with the base change of the quotient, even in positive characteristic.
-/
@[expose] public section

open CategoryTheory AlgebraicGeometry Set
namespace OrdinaryML.Honest
open SemiabelianVariety

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L]

/-- Universal property of a quotient by a reduced closed subgroup. -/
def ReducedQuotient {G Q : SemiabelianVariety L} (q : Hom G Q)
    (S : AddSubgroup G.RationalPoints) : Prop :=
  Function.Surjective (mapPoints q) ∧ (mapPoints q).ker = S ∧
    ∀ H (f : Hom G H), S ≤ (mapPoints f).ker →
      ∃ g : Hom Q H, ∀ x, mapPoints g (mapPoints q x) = mapPoints f x

/-- Base change of closed subgroups and fppf quotients from the algebraic
closure of the prime field. The pointwise extensionality is for reduced
sources over the algebraically closed field L. -/
structure ConstantModels (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] : Prop where
  ext : ∀ {G H : SemiabelianVariety L} (f g : Hom G H),
    (∀ x, mapPoints f x = mapPoints g x) → f = g
  /-- Models of the constant points. Multiplication kernels are finite over
  the constants and the closure of a set of rational points is defined
  over their field. -/
  points : ∀ C : SemiabelianVariety L, C.IsConstant p → ∃ D : Set C.RationalPoints,
    (∀ x, IsOfFinAddOrder x → x ∈ D) ∧
    (∀ T ⊆ D, closure T ∈ ConstClosed p C) ∧
    (∀ x ∈ D, ∃ H : AddSubgroup C.RationalPoints, (H : Set C.RationalPoints).Finite ∧ x ∈ H) ∧
    (∀ Y ∈ ConstClosed p C, Y ⊆ closure (Y ∩ D))
  /-- Formation of a connected reduced closed subgroup over the constants
  and base change of its inclusion. -/
  subgroup : ∀ C : SemiabelianVariety L, C.IsConstant p → ∀ S : AddSubgroup C.RationalPoints,
    (S : Set C.RationalPoints) ∈ ConstClosed p C → IsIrreducible (S : Set C.RationalPoints) →
    ∃ (U : SemiabelianVariety L) (i : Hom U C),
      U.IsConstant p ∧ IsClosedImmersion i.hom.hom.left ∧ range (mapPoints i) = S
  /-- Formation of the quotient by a closed subgroup defined over the
  constants, followed by base change. -/
  quotient : ∀ C : SemiabelianVariety L, C.IsConstant p → ∀ S : AddSubgroup C.RationalPoints,
    (S : Set C.RationalPoints) ∈ ConstClosed p C →
    ∃ (V : SemiabelianVariety L) (q : Hom C V), V.IsConstant p ∧ ReducedQuotient q S

namespace ConstantModels
variable (M : ConstantModels p L) (B : GroupFacts p L)

private theorem dense_of_finite_subgroups {A : Type} [AddCommGroup A] [TopologicalSpace A]
    (Y P : Set A) (h : Y ⊆ closure (Y ∩ P))
    (hf : ∀ x ∈ P, ∃ H : AddSubgroup A, (H : Set A).Finite ∧ x ∈ H) :
    Y ⊆ closure (Y ∩ {x | IsOfFinAddOrder x}) := by
  refine h.trans (closure_mono ?_)
  intro x hx
  obtain ⟨H, hH, hxH⟩ := hf x hx.2
  exact ⟨hx.1, torsion_of_finite hH hxH⟩

include M in
theorem denseTorsion (C : SemiabelianVariety L) (hc : C.IsConstant p)
    (Y : Set C.RationalPoints) (hy : Y ∈ ConstClosed p C) :
    Y ⊆ closure (Y ∩ {x | IsOfFinAddOrder x}) := by
  obtain ⟨P, _, _, finiteFields, dense⟩ := M.points C hc
  exact dense_of_finite_subgroups Y P (dense Y hy) finiteFields

include M in
theorem image {A C : SemiabelianVariety L} (f : Hom A C) (ha : A.IsConstant p)
    (hc : C.IsConstant p) (Y : Set A.RationalPoints) (hy : Y ∈ ConstClosed p A) :
    closure (mapPoints f '' Y) ∈ ConstClosed p C := by
  obtain ⟨P, ht, hh, _, _⟩ := M.points C hc
  let S := Y ∩ {x | IsOfFinAddOrder x}
  have e : closure (mapPoints f '' Y) = closure (mapPoints f '' S) := by
    apply Subset.antisymm
    · apply closure_minimal _ isClosed_closure
      exact (image_mono (M.denseTorsion A ha Y hy)).trans
        (image_closure_subset_closure_image (continuous_mapPoints f))
    · exact closure_mono (image_mono inter_subset_left)
  rw [e]
  apply hh
  rintro _ ⟨x, hx, rfl⟩
  exact ht _ ((mapPoints f).isOfFinAddOrder hx.2)

include M in
theorem transport {U V : SemiabelianVariety L} (f : Hom U V) (g : Hom V U)
    (hg : Function.Surjective (mapPoints f))
    (he : ∀ x, mapPoints g (mapPoints f x) = x) (hc : V.IsConstant p) : U.IsConstant p := by
  have e : V.toGroupScheme ≅ U.toGroupScheme :=
    { hom := g
      inv := f
      hom_inv_id := M.ext _ _ (by
        intro x
        obtain ⟨x, rfl⟩ := hg x
        rw [mapPoints_comp, mapPoints_id, AddMonoidHom.comp_apply, he, AddMonoidHom.id_apply])
      inv_hom_id := M.ext _ _ (by
        intro x
        rw [mapPoints_comp, mapPoints_id, AddMonoidHom.comp_apply, he, AddMonoidHom.id_apply]) }
  obtain ⟨G, i, ⟨h⟩⟩ := hc
  exact ⟨G, i, ⟨h ≪≫ e⟩⟩

include M B in
theorem immersion (D : TorsionInputs p L) {U C : SemiabelianVariety L} (i : Hom U C)
    (hi : IsClosedImmersion i.hom.hom.left) (hc : C.IsConstant p) : U.IsConstant p := by
  let S := (mapPoints i).range
  have hs : IsClosed (S : Set C.RationalPoints) :=
    (isClosedEmbedding_of_isClosedImmersion i hi).isClosed_range
  obtain ⟨P, ht, hh, _, _⟩ := M.points C hc
  have hSC : (S : Set C.RationalPoints) ∈ ConstClosed p C := by
    have e := Set.Subset.antisymm (B.dense_subgroup D C S hs)
      (closure_minimal inter_subset_left hs)
    rw [e]
    exact hh _ (fun x hx => ht x hx.2)
  have : IrreducibleSpace U.RationalPoints := B.irreducibleSpace U
  have hIr : IsIrreducible (Set.range (mapPoints i)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (continuous_mapPoints i).continuousOn
  obtain ⟨V, j, hV, hj, eq⟩ := M.subgroup C hc S hSC hIr
  obtain ⟨f, hf⟩ := B.exists_factor j i hj eq.ge
  obtain ⟨g, hg⟩ := B.exists_factor i j hi eq.le
  have he (x : U.RationalPoints) : mapPoints g (mapPoints f x) = x :=
    injective_of_isClosedImmersion i hi ((hg _).trans (hf _))
  refine M.transport f g ?_ he hV
  intro x
  exact ⟨mapPoints g x, injective_of_isClosedImmersion j hj ((hf _).trans (hg _))⟩

include M in
theorem finiteQuotient (C : SemiabelianVariety L) (hc : C.IsConstant p)
    {Q : SemiabelianVariety L} (ρ : Hom C Q) (hs : Function.Surjective (mapPoints ρ))
    (hk : ((mapPoints ρ).ker : Set C.RationalPoints).Finite)
    (hu : ∀ H (f : Hom C H), (mapPoints ρ).ker ≤ (mapPoints f).ker →
      ∃ g : Hom Q H, ∀ x, mapPoints g (mapPoints ρ x) = mapPoints f x) : Q.IsConstant p := by
  obtain ⟨P, ht, hh, _, _⟩ := M.points C hc
  have hclosed : ((mapPoints ρ).ker : Set C.RationalPoints) ∈ ConstClosed p C := by
    rw [← hk.isClosed.closure_eq]
    apply hh
    intro x hx
    exact ht x (torsion_of_finite hk hx)
  obtain ⟨V, q, hV, hq, eq, univ⟩ := M.quotient C hc _ hclosed
  obtain ⟨f, hf⟩ := hu V q eq.ge
  obtain ⟨g, hg⟩ := univ Q ρ le_rfl
  have he (x : Q.RationalPoints) : mapPoints g (mapPoints f x) = x := by
    obtain ⟨x, rfl⟩ := hs x
    rw [hf, hg]
  refine M.transport f g ?_ he hV
  intro x
  obtain ⟨x, rfl⟩ := hq x
  exact ⟨_, hf x⟩

end ConstantModels
end OrdinaryML.Honest
