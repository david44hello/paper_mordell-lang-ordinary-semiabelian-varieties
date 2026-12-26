-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.ModelCompletion

/-!
# Points over fields of definition

Fix a model once, over a finitely generated subfield of L. Base
extension of points is precomposition on the functor of points. All
larger fields use this same model, avoiding independent choices of forms.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry MonObj

namespace OrdinaryML.Honest
variable {B R T : Type} [CommRing B] [CommRing R] [CommRing T]

def PointsAt (M : GroupScheme B) (e : B →+* R) :=
  Additive (Over.mk (Spec.map (CommRingCat.ofHom e)) ⟶ M.X)

noncomputable instance (M : GroupScheme B) (e : B →+* R) : AddGroup (PointsAt M e) :=
  inferInstanceAs (AddGroup (Additive (Over.mk (Spec.map (CommRingCat.ofHom e)) ⟶ M.X)))

namespace PointsAt
variable {M : GroupScheme B} {e : B →+* R} {f : B →+* T}

noncomputable def arrow (x : PointsAt M e) : Spec (.of R) ⟶ M.X.left :=
  (Additive.toMul x).left

theorem ext {x y : PointsAt M e} (h : arrow x = arrow y) : x = y :=
  Over.OverMorphism.ext (f := Additive.toMul x) (g := Additive.toMul y) h

noncomputable def extend (u : R →+* T) (hu : u.comp e = f) :
    PointsAt M e →+ PointsAt M f :=
  let g : Over.mk (Spec.map (CommRingCat.ofHom f)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom e)) :=
    Over.homMk (Spec.map (CommRingCat.ofHom u)) (by
      change Spec.map (CommRingCat.ofHom u) ≫ Spec.map (CommRingCat.ofHom e) =
        Spec.map (CommRingCat.ofHom f)
      rw [← Spec.map_comp, ← hu]
      rfl)
  { toFun x := Additive.ofMul (g ≫ Additive.toMul x)
    map_zero' := congrArg Additive.ofMul (MonObj.comp_one (M := M.X) g)
    map_add' x y := congrArg Additive.ofMul (MonObj.comp_mul g (Additive.toMul x) (Additive.toMul y)) }

theorem arrow_extend (u : R →+* T) (hu : u.comp e = f) (x : PointsAt M e) :
    arrow (extend u hu x) = Spec.map (CommRingCat.ofHom u) ≫ arrow x := rfl

end PointsAt

variable {L : Type} [Field L] {G : SemiabelianVariety L}

/-- A choice of field of definition and a model. The last two entries
are the usual group identification by the pullback universal property,
with its action on the underlying morphism specified. -/
structure FieldModel (G : SemiabelianVariety L) where
  D : Subfield L
  fg : SubfieldFG D
  model : GroupScheme D
  fibre : GroupScheme.baseChange D.subtype model ≅ G.toGroupScheme
  equiv : G.RationalPoints ≃+ PointsAt model D.subtype
  realizes : ∀ x, (equiv x).arrow = modelPoint (A := G) fibre x

namespace FieldModel
variable (V : FieldModel G) {K K' : Subfield L}

noncomputable def pt (x : G.RationalPoints) := (V.equiv x).arrow

theorem pt_injective : Function.Injective V.pt :=
  fun _ _ h => V.equiv.injective (PointsAt.ext h)

noncomputable def fromField (h : V.D ≤ K) :
    PointsAt V.model (Subfield.inclusion h) →+ G.RationalPoints :=
  V.equiv.symm.toAddMonoidHom.comp (PointsAt.extend K.subtype (f := V.D.subtype) rfl)

theorem pt_fromField (h : V.D ≤ K) (x : PointsAt V.model (Subfield.inclusion h)) :
    V.pt (V.fromField h x) = Spec.map (CommRingCat.ofHom K.subtype) ≫ x.arrow := by
  unfold pt fromField
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  rfl

open scoped Classical in
noncomputable def rational (K : Subfield L) : AddSubgroup G.RationalPoints :=
  if h : V.D ≤ K then (V.fromField h).range else ⊥

theorem rational_iff (h : V.D ≤ K) (x : G.RationalPoints) :
    x ∈ V.rational K ↔ ∃ t : PointsAt V.model (Subfield.inclusion h),
      V.pt x = Spec.map (CommRingCat.ofHom K.subtype) ≫ t.arrow := by
  rw [rational, dite_eq_left h]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, V.pt_fromField h t⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, V.pt_injective ((V.pt_fromField h t).trans ht.symm)⟩

theorem rational_mono (h : K ≤ K') : V.rational K ≤ V.rational K' := by
  by_cases hd : V.D ≤ K
  · intro x hx
    obtain ⟨t, ht⟩ := (V.rational_iff hd x).mp hx
    refine (V.rational_iff (hd.trans h) x).mpr ⟨PointsAt.extend (f := Subfield.inclusion (hd.trans h)) (Subfield.inclusion h) rfl t, ?_⟩
    erw [ht, PointsAt.arrow_extend, ← Category.assoc, ← Spec.map_comp]
    rfl
  · rw [rational, dite_eq_right hd]
    exact bot_le

theorem fixes (h : V.D ≤ K) (σ : L ≃ₐ[K] L) :
    σ.toRingEquiv.toRingHom.comp V.D.subtype = V.D.subtype :=
  RingHom.ext fun x => σ.commutes (Subfield.inclusion h x)

noncomputable def move (h : V.D ≤ K) (σ : L ≃ₐ[K] L) : G.RationalPoints →+ G.RationalPoints :=
  V.equiv.symm.toAddMonoidHom.comp
    ((PointsAt.extend σ.toRingEquiv.toRingHom (V.fixes h σ)).comp V.equiv.toAddMonoidHom)

theorem pt_move (h : V.D ≤ K) (σ : L ≃ₐ[K] L) (x : G.RationalPoints) :
    V.pt (V.move h σ x) = Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ V.pt x := by
  unfold move pt
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  rfl

theorem undo (h : V.D ≤ K) (σ : L ≃ₐ[K] L) (x : G.RationalPoints) :
    V.move h σ.symm (V.move h σ x) = x := by
  apply V.pt_injective
  have he : CommRingCat.ofHom σ.toRingEquiv.toRingHom ≫
      CommRingCat.ofHom σ.symm.toRingEquiv.toRingHom = 𝟙 _ := by
    ext z
    exact σ.symm_apply_apply z
  rw [pt_move, pt_move, ← Category.assoc, ← Spec.map_comp, he, Spec.map_id, Category.id_comp]

open scoped Classical in
noncomputable def act (K : Subfield L) (σ : L ≃ₐ[K] L) : G.RationalPoints ≃+ G.RationalPoints :=
  if h : V.D ≤ K then
    { (V.move h σ) with
      invFun := V.move h σ.symm
      left_inv := V.undo h σ
      right_inv := V.undo h σ.symm }
  else AddEquiv.refl _

theorem pt_act (h : V.D ≤ K) (σ : L ≃ₐ[K] L) (x : G.RationalPoints) :
    V.pt (V.act K σ x) = Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ V.pt x := by
  rw [act, dite_eq_left h]
  exact V.pt_move h σ x

theorem act_mul (h : V.D ≤ K) (σ τ : L ≃ₐ[K] L) (x : G.RationalPoints) :
    V.act K (σ * τ) x = V.act K σ (V.act K τ x) := by
  apply V.pt_injective
  rw [pt_act _ h, pt_act _ h, pt_act _ h, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem act_rat (h : V.D ≤ K) (σ : L ≃ₐ[K] L) (x : G.RationalPoints)
    (hx : x ∈ V.rational K) : V.act K σ x = x := by
  obtain ⟨t, ht⟩ := (V.rational_iff h x).mp hx
  apply V.pt_injective
  have he : CommRingCat.ofHom K.subtype ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom =
      CommRingCat.ofHom K.subtype := by
    ext z
    exact σ.commutes z
  rw [pt_act _ h, ht, ← Category.assoc, ← Spec.map_comp, he]

end FieldModel
end OrdinaryML.Honest
