-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.ProjectionSpread

/-! # Restricting section germs along either of the two field maps -/
@[expose] public section
open CategoryTheory AlgebraicGeometry
namespace OrdinaryML.Honest

section Change
variable {B R S T : Type} [CommRing B] [CommRing R] [CommRing S] [CommRing T]

theorem lift_change {a : B} {f : B →+* R} {g : B →+* S}
    (hl : IsUnit (f a)) (hr : IsUnit (g a)) (e : R →+* S) (he : e.comp f = g) :
    e.comp (IsLocalization.Away.lift (S := Localization.Away a) a hl) =
      IsLocalization.Away.lift a hr := by
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  rw [RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp, he]

theorem SectionGerm.arrow_atRing {a : B} {M : GroupScheme (Localization.Away a)}
    (s : SectionGerm a M) (f : B →+* R) (ha : IsUnit (f a)) (hb : IsUnit (f s.b)) :
    (s.atRing f ha hb).arrow = Spec.map (CommRingCat.ofHom
      (IsLocalization.Away.lift (S := Localization.Away (a * s.b)) (a * s.b)
        (show IsUnit (f (a * s.b)) by rw [map_mul]; exact ha.mul hb))) ≫ s.s.arrow := rfl

theorem SectionGerm.naturality {a : B} {M : GroupScheme (Localization.Away a)}
    (s : SectionGerm a M) {f : B →+* R} {g : B →+* S}
    (ha : IsUnit (f a)) (hb : IsUnit (f s.b)) (ha' : IsUnit (g a)) (hb' : IsUnit (g s.b))
    (e : R →+* T) (e' : S →+* T) (he : e.comp f = e'.comp g) :
    Spec.map (CommRingCat.ofHom e) ≫ (s.atRing f ha hb).arrow =
      Spec.map (CommRingCat.ofHom e') ≫ (s.atRing g ha' hb').arrow := by
  have ht : IsUnit (e.comp f (a * s.b)) := by
    rw [map_mul]
    exact (ha.map e).mul (hb.map e)
  rw [s.arrow_atRing, s.arrow_atRing, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  have hf : IsUnit (f (a * s.b)) := by rw [map_mul]; exact ha.mul hb
  have hg : IsUnit (g (a * s.b)) := by rw [map_mul]; exact ha'.mul hb'
  exact congrArg CommRingCat.ofHom
    ((lift_change hf ht e rfl).trans (lift_change hg ht e' he.symm).symm)

end Change

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [CharP L p]
    {K : Subfield L} {A H : SemiabelianVariety L} {D : Type} [Fintype D]
    {U : FunctionRing p K} {z : D → A.RationalPoints} {O : FactorSpread U.j A z}
    {P : Spread p K}

namespace FactorSpread

noncomputable def overPerfect (O : FactorSpread U.j A z) (d : D) : PointsAt O.model O.atPerfect :=
  (O.germ d).atRing U.perfectMap (U.perfectMap_unit O.unit) (U.perfectMap_unit (O.germUnit d))

omit [CharP L p] [Fintype D] in
theorem overPerfect_eq (O : FactorSpread U.j A z) (d : D) :
    PointsAt.extend (perfSub U.coeff).subtype O.generic_compat (O.overPerfect d) =
      O.fibre.equiv (z d) := by
  apply PointsAt.ext
  rw [← O.represents d, PointsAt.arrow_extend]
  have hh : (perfSub U.coeff).subtype.comp U.perfectMap = (RingHom.id L).comp U.j :=
    RingHom.ext U.coe_toCoeff
  have eq := (O.germ d).naturality (U.perfectMap_unit O.unit)
    (U.perfectMap_unit (O.germUnit d)) O.unit (O.germUnit d)
    (perfSub U.coeff).subtype (RingHom.id L) hh
  rw [show CommRingCat.ofHom (RingHom.id L) = 𝟙 _ from rfl, Spec.map_id, Category.id_comp] at eq
  exact eq

end FactorSpread

/-- The two extensions of a single chosen arc. -/
structure LocalBranch (O : FactorSpread U.j A z)
    (S : FunctionRing.Placement U P O.denominator) (a : Arc P) where
  e : perfSub U.coeff →+* LocalKbar P.k
  ring : e.comp U.perfectMap = (ιR p P.k 0).comp (S.intoSeries a)
  field : ∀ x : perfSub K, e (Subfield.inclusion U.le_perfect x) = a.e x
  finiteLevel : ∀ x, e x ∈ KInf p P.k

noncomputable def FunctionRing.Placement.branch (S : FunctionRing.Placement U P O.denominator)
    (a : Arc P) : LocalBranch O S a :=
  let h := S.localEmbedding a
  ⟨h.choose, RingHom.ext h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

namespace LocalBranch
variable {S : FunctionRing.Placement U P O.denominator} {a : Arc P}
    (b : LocalBranch O S a)

noncomputable def ringMap (S : FunctionRing.Placement U P O.denominator) (a : Arc P) :
    Localization.Away O.a →+* PowerSeries P.k :=
  IsLocalization.Away.lift O.a (O.baseUnit _ (S.invert a))

theorem square : b.e.comp O.atPerfect = (ιR p P.k 0).comp (ringMap S a) := by
  have ht := (U.perfectMap_unit O.unit).map b.e
  exact (lift_change (U.perfectMap_unit O.unit) (show IsUnit (b.e.comp U.perfectMap O.a) from ht)
    b.e rfl).trans (lift_change (O.baseUnit _ (S.invert a)) _ (ιR p P.k 0) b.ring.symm).symm

theorem commute (d : D) :
    (PointsAt.extend b.e b.square (O.overPerfect d)).arrow =
      Spec.map (CommRingCat.ofHom (ιR p P.k 0)) ≫
        (O.restrictPoint (S.intoSeries a) (S.invert a) d).arrow := by
  rw [PointsAt.arrow_extend]
  exact (O.germ d).naturality _ _ _ _ b.e (ιR p P.k 0) b.ring

end LocalBranch
end OrdinaryML.Honest
