-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.FieldDescent

/-! # Transport of points on one spread model along field embeddings -/
@[expose] public section
open CategoryTheory AlgebraicGeometry Limits
namespace OrdinaryML.Honest

variable {R B : Type} [CommRing R] [CommRing B]
    {L E Ω : Type} [Field L] [Field E] [Field Ω]

/-- Restriction from a field to an overfield is faithful on scheme points.
An affine open containing their common image reduces this to injectivity
of the field map. -/
theorem spec_cancel (e : E →+* L) {X : Scheme} {x y : Spec (.of E) ⟶ X}
    (he : Spec.map (CommRingCat.ofHom e) ≫ x = Spec.map (CommRingCat.ofHom e) ≫ y) :
    x = y := by
  let c := Spec.map (CommRingCat.ofHom e) (IsLocalRing.closedPoint L)
  have hxy : x c = y c := congrArg (fun f : Spec (.of L) ⟶ X => f (IsLocalRing.closedPoint L)) he
  obtain ⟨A, j, _, hj, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x c) (by trivial)
  have hx : Set.range x ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z c]
  have hy : Set.range y ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z c, ← hxy]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j x hx)
  obtain ⟨b, hb⟩ := Spec.map_surjective (IsOpenImmersion.lift j y hy)
  have ha' : Spec.map a ≫ j = x := ha ▸ IsOpenImmersion.lift_fac j x hx
  have hb' : Spec.map b ≫ j = y := hb ▸ IsOpenImmersion.lift_fac j y hy
  rw [← ha', ← hb', ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at he
  have hg := Spec.map_injective ((cancel_mono j).mp he)
  have hab : a = b := by
    ext z
    exact e.injective (congrArg (fun f : A ⟶ CommRingCat.of L => f z) hg)
  rw [← ha', ← hb', hab]

theorem PointsAt.extend_inj {M : GroupScheme R} {u : R →+* E} {f : R →+* L}
    (e : E →+* L) (he : e.comp u = f) : Function.Injective (PointsAt.extend (M := M) e he) :=
  fun _ _ h => PointsAt.ext (spec_cancel e (congrArg PointsAt.arrow h))

/-- Functor-of-points identification for a given base change. -/
structure PointFibre (M : GroupScheme R) (j : R →+* L) (A : SemiabelianVariety L) where
  iso : GroupScheme.baseChange j M ≅ A.toGroupScheme
  equiv : A.RationalPoints ≃+ PointsAt M j
  realizes : ∀ x, (equiv x).arrow = modelPoint (A := A) iso x

namespace PointFibre
variable {A : SemiabelianVariety L} {A' : SemiabelianVariety Ω}
    {M : GroupScheme R} {j : R →+* L} {v : R →+* Ω} {u : R →+* E}
    (s : PointFibre M j A) (t : PointFibre M v A')
    (l : E →+* L) (hl : l.comp u = j) (r : E →+* Ω) (hr : r.comp u = v)

/-- An additive map whose image lies in the E-valued points can be lifted
uniquely and additively to that group. -/
noncomputable def descend {D : Type} [AddCommGroup D] (f : D →+ A.RationalPoints)
    (h : ∀ x, ∃ y : PointsAt M u, PointsAt.extend l hl y = s.equiv (f x)) :
    D →+ PointsAt M u where
  toFun x := (h x).choose
  map_zero' := by
    apply PointsAt.extend_inj l hl
    rw [(h 0).choose_spec, map_zero, map_zero, map_zero]
  map_add' x y := by
    apply PointsAt.extend_inj l hl
    rw [(h (x+y)).choose_spec, map_add, map_add, map_add, (h x).choose_spec, (h y).choose_spec]

variable {D : Type} [AddCommGroup D] (f : D →+ A.RationalPoints)
    (h : ∀ x, ∃ y : PointsAt M u, PointsAt.extend l hl y = s.equiv (f x))

noncomputable def transport : D →+ A'.RationalPoints :=
  t.equiv.symm.toAddMonoidHom.comp ((PointsAt.extend r hr).comp (s.descend l hl f h))

theorem evaluate (x : D) :
    t.equiv (s.transport t l hl r hr f h x) = PointsAt.extend r hr ((h x).choose) :=
  t.equiv.apply_symm_apply _

theorem reflect {x y : D} (he : s.transport t l hl r hr f h x = s.transport t l hl r hr f h y) :
    f x = f y := by
  have e := congrArg t.equiv he
  rw [evaluate, evaluate] at e
  have he' := PointsAt.extend_inj r hr e
  apply s.equiv.injective
  rw [← (h x).choose_spec, ← (h y).choose_spec, he']

/-- A common section specializes to the transported point. -/
theorem section_eq (x : D) (z : PointsAt M u) (hz : PointsAt.extend l hl z = s.equiv (f x)) :
    t.equiv (s.transport t l hl r hr f h x) = PointsAt.extend r hr z := by
  have he := PointsAt.extend_inj (M := M) l hl ((h x).choose_spec.trans hz.symm)
  rw [evaluate, he]

end PointFibre
end OrdinaryML.Honest
