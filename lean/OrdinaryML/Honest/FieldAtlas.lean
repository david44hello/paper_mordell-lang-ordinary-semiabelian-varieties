-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.PointCoordinates

/-!
# A coordinate tuple on a finite affine cover

Choose a chart from the image in the original model. The choice is
constant on each automorphism orbit. Encode the index by a vector with
a single 1, then append the evaluations of the algebra generators.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry
namespace OrdinaryML.Honest
variable {L : Type} [Field L] {G : SemiabelianVariety L} {V : FieldModel G}
    {K : Subfield L}

structure FieldAtlas (V : FieldModel G) where
  count : ℕ
  size : ℕ
  chart : Fin count → PointChart V size
  covers : ∀ z : V.model.X.left, ∃ i, z ∈ Set.range (chart i).j

namespace FieldAtlas
variable (U : FieldAtlas V)

noncomputable def index (x : G.RationalPoints) : Fin U.count :=
  (U.covers (V.pt x (IsLocalRing.closedPoint L))).choose

theorem available (x : G.RationalPoints) : ∃ φ, (U.chart (U.index x)).represents x φ :=
  (U.chart (U.index x)).exists_evaluation x (U.covers _).choose_spec

noncomputable def evaluation (x : G.RationalPoints) : (U.chart (U.index x)).A →ₐ[V.D] L :=
  (U.available x).choose

theorem represents (x : G.RationalPoints) :
    (U.chart (U.index x)).represents x (U.evaluation x) :=
  (U.available x).choose_spec

noncomputable def tuple (x : G.RationalPoints) : Fin U.size → L :=
  fun j => U.evaluation x ((U.chart (U.index x)).gen j)

noncomputable def coords (x : G.RationalPoints) : Fin (U.count + U.size) → L :=
  Fin.append (fun i => if i = U.index x then 1 else 0) (U.tuple x)

theorem tuple_at {i : Fin U.count} {x : G.RationalPoints} (hi : U.index x = i)
    {φ : (U.chart i).A →ₐ[V.D] L} (he : (U.chart i).represents x φ) :
    U.tuple x = fun j => φ ((U.chart i).gen j) := by
  subst i
  rw [← (U.chart _).eval_unique (U.represents x) he]
  rfl

theorem rational_iff (h : V.D ≤ K) (x : G.RationalPoints) :
    x ∈ V.rational K ↔ ∀ i, U.coords x i ∈ K := by
  constructor
  · intro hx i
    cases i using Fin.addCases with
    | left i =>
      rw [coords, Fin.append_left]
      split <;> simp
    | right i =>
      rw [coords, Fin.append_right]
      exact (U.chart _).coords_of_rational h (U.represents x) hx i
  · intro hx
    apply (U.chart _).rational_of_coords h (U.represents x)
    intro i
    simpa only [coords, Fin.append_right, tuple] using hx (Fin.natAdd U.count i)

theorem index_act (h : V.D ≤ K) (σ : L ≃ₐ[K] L) (x : G.RationalPoints) :
    U.index (V.act K σ x) = U.index x := by
  have he : V.pt (V.act K σ x) (IsLocalRing.closedPoint L) = V.pt x (IsLocalRing.closedPoint L) := by
    rw [V.pt_act h]
    exact congrArg (V.pt x) (Subsingleton.elim _ _)
  exact congrArg (fun z => (U.covers z).choose) he

theorem tuple_act (h : V.D ≤ K) (σ : L ≃ₐ[K] L) (x : G.RationalPoints) :
    U.tuple (V.act K σ x) = fun j => σ (U.tuple x j) := by
  let g : L →ₐ[V.D] L :=
    { σ.toRingEquiv.toRingHom with
      commutes' := fun d => σ.commutes (Subfield.inclusion h d) }
  let φ := g.comp (U.evaluation x)
  apply U.tuple_at (U.index_act h σ x) (φ := φ)
  change Spec.map (CommRingCat.ofHom (U.evaluation x).toRingHom ≫
    CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, V.pt_act h]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ f)
    (U.represents x)

theorem coords_act (h : V.D ≤ K) (σ : L ≃ₐ[K] L) (x : G.RationalPoints) :
    U.coords (V.act K σ x) = fun j => σ (U.coords x j) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    rw [coords, coords, Fin.append_left, Fin.append_left, U.index_act h]
    split <;> simp
  | right j => rw [coords, coords, Fin.append_right, Fin.append_right, U.tuple_act h]

theorem injective : Function.Injective U.coords := by
  intro x y he
  have hi : U.index x = U.index y := by
    by_contra hn
    have h := congrFun he (Fin.castAdd U.size (U.index x))
    simp only [coords, Fin.append_left, ↓reduceIte, hn, one_ne_zero] at h
  have ht : U.tuple x = U.tuple y := by
    funext i
    simpa only [coords, Fin.append_right] using congrFun he (Fin.natAdd U.count i)
  have hu : ∀ (i : Fin U.count) (hx : U.index x = i) (hy : U.index y = i)
      (φ ψ : (U.chart i).A →ₐ[V.D] L), (U.chart i).represents x φ →
      (U.chart i).represents y ψ → x = y := by
    intro i hx hy φ ψ hφ hψ
    rw [U.tuple_at hx hφ, U.tuple_at hy hψ] at ht
    have heq : φ = ψ := by
      apply AlgHom.ext_of_adjoin_eq_top (U.chart i).spans
      rintro _ ⟨j, rfl⟩
      exact congrFun ht j
    subst ψ
    exact V.pt_injective (hφ.symm.trans hψ)
  have hxy : ∃ ψ, (U.chart (U.index x)).represents y ψ := hi.symm ▸ U.available y
  obtain ⟨ψ, hψ⟩ := hxy
  exact hu _ rfl hi.symm _ ψ (U.represents x) hψ

/-- Thus the intermediate field used to measure the degree of a point
in Claim 2.5 of [GM] is its actual smallest field of rationality over K. -/
theorem field_le_iff (h : V.D ≤ K) (x : G.RationalPoints) (E : IntermediateField K L) :
    IntermediateField.adjoin K (Set.range (U.coords x)) ≤ E ↔ x ∈ V.rational E.toSubfield := by
  have hi : V.D ≤ E.toSubfield := fun z hz => E.algebraMap_mem ⟨z, h hz⟩
  rw [IntermediateField.adjoin_le_iff, U.rational_iff hi]
  exact Set.range_subset_iff

end FieldAtlas
end OrdinaryML.Honest
