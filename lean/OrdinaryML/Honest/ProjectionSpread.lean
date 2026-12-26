-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.CoefficientField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Ordinary reduction, constant models and descent of a single projection -/
@[expose] public section
open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
namespace OrdinaryML.Honest
open SemiabelianVariety

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [CharP L p]
    {K : Subfield L} {A H : SemiabelianVariety L} {D : Type}

/-- On a good open the ordinary factor is an extension of a smooth
proper group with ordinary geometric abelian fibres by a split torus.
The exact sequence and the ordinary condition persist on the whole open. -/
def GoodOrdinaryOver (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (M : GroupScheme R) : Prop :=
  IsCommMonObj M.X ∧ Smooth M.X.hom ∧ QuasiCompact M.X.hom ∧ IsSeparated M.X.hom ∧
  ∃ (t : ℕ) (B : GroupScheme R) (i : GroupScheme.splitTorus R t ⟶ M) (q : M ⟶ B),
    Smooth B.X.hom ∧ IsProper B.X.hom ∧ Smooth q.hom.hom.left ∧
    Surjective q.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) q.hom.hom η ∧
    ∀ (E : Type) [Field E] [IsAlgClosed E] [CharP E p] (e : R →+* E),
      ∃ V : AbelianVariety E, Nonempty (GroupScheme.baseChange e B ≅ .mk V.toOver) ∧
        V.IsOrdinary p

/-- The second factor on its own open comes from a finite field. -/
def ConstantOver (p : ℕ) {R : Type} [CommRing R] (M : GroupScheme R) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p)
    (e : k →+* R) (C : SemiabelianVariety k), Nonempty (GroupScheme.baseChange e C.toGroupScheme ≅ M)

namespace FactorSpread
variable {U : FunctionRing p K} {z : D → A.RationalPoints} (O : FactorSpread U.j A z)

noncomputable def atGeneric : Localization.Away O.a →+* U.coeff :=
  IsLocalization.Away.lift O.a (U.coeff_unit O.unit)

noncomputable def atPerfect : Localization.Away O.a →+* perfSub U.coeff :=
  IsLocalization.Away.lift O.a (U.perfectMap_unit O.unit)

omit [CharP L p] in
theorem generic_compat : (perfSub U.coeff).subtype.comp O.atPerfect =
    IsLocalization.Away.lift O.a O.unit := by
  apply IsLocalization.ringHom_ext (Submonoid.powers O.a)
  rw [RingHom.comp_assoc, atPerfect, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
  exact RingHom.ext U.coe_toCoeff

omit [CharP L p] in
theorem tower_compat (h : U.coeff ≤ perfSub U.coeff) :
    (Subfield.inclusion h).comp O.atGeneric = O.atPerfect := by
  apply IsLocalization.ringHom_ext (Submonoid.powers O.a)
  rw [RingHom.comp_assoc, atGeneric, atPerfect, IsLocalization.Away.lift_comp,
    IsLocalization.Away.lift_comp]
  rfl

/-- Descent of the one morphism to the generic fibre of one factor.
The condition is an equality of geometric morphisms over L. It
makes no reference to a place, a local point map or reduction. -/
def Projection (V : FieldModel H) (h : V.D ≤ K) (f : Hom H A) : Prop :=
  ∃ g : V.over (h.trans U.le_coeff) ⟶ GroupScheme.baseChange O.atGeneric O.model,
    ∀ x, V.project (h.trans U.le_coeff) x ≫ g.hom.hom.left ≫
      pullback.fst O.model.X.hom (Spec.map (CommRingCat.ofHom O.atGeneric)) =
        (O.fibre.equiv (mapPoints f x)).arrow

variable {V : FieldModel H} {h : V.D ≤ K} {f : Hom H A}

theorem projected (hg : O.Projection V h f) (x : V.rational (perfSub K)) :
    ∃ y : PointsAt O.model O.atPerfect,
      PointsAt.extend (perfSub U.coeff).subtype O.generic_compat y =
        O.fibre.equiv (mapPoints f x.val) := by
  obtain ⟨g, he⟩ := hg
  let hd := h.trans U.le_coeff
  have hp : U.coeff ≤ perfSub U.coeff := fun a ha =>
    (perfectClosure U.coeff L).algebraMap_mem ⟨a, ha⟩
  obtain ⟨t, ht, hx⟩ := V.project_on_rational hd hp x.val
    (V.rational_mono U.le_perfect x.property)
  let pr : (GroupScheme.baseChange O.atGeneric O.model).X.left ⟶ O.model.X.left :=
    pullback.fst O.model.X.hom (Spec.map (CommRingCat.ofHom O.atGeneric))
  let y := t ≫ g.hom.hom.left ≫ pr
  have hpr : pr ≫ O.model.X.hom = (GroupScheme.baseChange O.atGeneric O.model).X.hom ≫
      Spec.map (CommRingCat.ofHom O.atGeneric) := pullback.condition
  have hy : y ≫ O.model.X.hom = Spec.map (CommRingCat.ofHom O.atPerfect) := by
    unfold y
    rw [Category.assoc, Category.assoc, hpr, ← Category.assoc g.hom.hom.left, Over.w,
      ← Category.assoc, ht, ← Spec.map_comp]
    exact congrArg Spec.map (congrArg CommRingCat.ofHom (O.tower_compat hp))
  let w : PointsAt O.model O.atPerfect := Additive.ofMul (Over.homMk y hy)
  refine ⟨w, PointsAt.ext ?_⟩
  rw [PointsAt.arrow_extend, ← he, hx, Category.assoc]
  rfl

end FactorSpread
end OrdinaryML.Honest
