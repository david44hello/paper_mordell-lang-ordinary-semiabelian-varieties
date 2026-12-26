-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.Transport
public import OrdinaryML.Honest.Arc
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Local models and restriction of a rational section

Each group can spread over its own principal open. Each point can extend
on a still smaller principal open of that model. Using the universal
property of the localization and of the pullback we obtain sections of
the same base-changed group once the denominators are units.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace OrdinaryML.Honest

variable {B R T : Type} [CommRing B] [CommRing R] [CommRing T]

/-- One section of a group model over D(a), spreading a little further
on D(a b). Section domains may differ even for the same group. -/
structure SectionGerm (a : B) (M : GroupScheme (Localization.Away a)) where
  b : B
  ne : b ≠ 0
  s : PointsAt M (IsLocalization.Away.awayToAwayRight
    (S := Localization.Away a) (P := Localization.Away (a * b)) a b)

namespace SectionGerm
variable {a : B} {M : GroupScheme (Localization.Away a)} (s : SectionGerm a M)

/-- Every ring in which both denominators become units inherits the section. -/
noncomputable def atRing (φ : B →+* R) (ha : IsUnit (φ a)) (hb : IsUnit (φ s.b)) :
    PointsAt M (IsLocalization.Away.lift a ha) :=
  let h : IsUnit (φ (a * s.b)) := (map_mul φ a s.b).symm ▸ ha.mul hb
  PointsAt.extend (IsLocalization.Away.lift (a * s.b) h) (by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq,
      IsLocalization.Away.lift_eq]) s.s

end SectionGerm

variable {D : Type} {L : Type} [Field L]

/-- A single group over a principal open. The geometric generic fibre
and each germ represent the specified variety and the specified point.
For the ordinary factor take the principal open inside the ordinary
locus, for the constant factor use the model from the field of constants. -/
structure FactorSpread (j : B →+* L) (G : SemiabelianVariety L)
    (points : D → G.RationalPoints) where
  a : B
  unit : IsUnit (j a)
  model : GroupScheme (Localization.Away a)
  fibre : PointFibre model (IsLocalization.Away.lift a unit) G
  germ : D → SectionGerm a model
  germUnit : ∀ d, IsUnit (j (germ d).b)
  represents : ∀ d,
    (germ d).atRing j unit (germUnit d) = fibre.equiv (points d)

namespace FactorSpread
variable {j : B →+* L} {G : SemiabelianVariety L} {points : D → G.RationalPoints}
    (V : FactorSpread j G points) [Fintype D]

noncomputable def denominator : B := V.a * ∏ d, (V.germ d).b

theorem nonzero : V.denominator ≠ 0 := by
  suffices IsUnit (j V.denominator) by
    intro h
    rw [h, map_zero] at this
    exact this.ne_zero rfl
  rw [denominator, map_mul, map_prod]
  exact V.unit.mul (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun d _ =>
    (V.germUnit d).ne_zero))

variable (φ : B →+* R) (h : IsUnit (φ V.denominator))

include h in
theorem baseUnit : IsUnit (φ V.a) :=
  isUnit_of_dvd_unit (map_dvd φ (dvd_mul_right _ _)) h

include h in
theorem pointUnit (d : D) : IsUnit (φ (V.germ d).b) := by
  apply isUnit_of_dvd_unit _ h
  apply map_dvd
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ d)) _

noncomputable def restrictPoint (h : IsUnit (φ V.denominator)) (d : D) :
    PointsAt V.model (IsLocalization.Away.lift V.a (V.baseUnit φ h)) :=
  (V.germ d).atRing φ (V.baseUnit φ h) (V.pointUnit φ h d)

end FactorSpread
end OrdinaryML.Honest
