-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.FieldModel

/-!
# Descent of closed sets and homomorphisms

All fields are subfields of the ambient field. Work with the projection
of a geometric point to the chosen model extended to an intermediate
field. The image in the underlying scheme is unchanged by automorphisms
over that intermediate field.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry Limits
namespace OrdinaryML.Honest
namespace FieldModel

variable {L : Type} [Field L] {G H : SemiabelianVariety L}
    (V : FieldModel G) (W : FieldModel H) {K E : Subfield L}

noncomputable abbrev over (h : V.D ≤ E) : GroupScheme E :=
  GroupScheme.baseChange (Subfield.inclusion h) V.model

noncomputable def forget (h : V.D ≤ E) : (V.over h).X.left ⟶ V.model.X.left :=
  pullback.fst V.model.X.hom (Spec.map (CommRingCat.ofHom (Subfield.inclusion h)))

theorem forget_comm (h : V.D ≤ E) : V.forget h ≫ V.model.X.hom =
    (V.over h).X.hom ≫ Spec.map (CommRingCat.ofHom (Subfield.inclusion h)) :=
  pullback.condition

/-- Projection to the E-model of a point with values in a larger field. -/
noncomputable def overPoint (h : V.D ≤ E) (u : E →+* K)
    (t : PointsAt V.model (u.comp (Subfield.inclusion h))) :
    Spec (.of K) ⟶ (V.over h).X.left :=
  pullback.lift t.arrow (Spec.map (CommRingCat.ofHom u)) (by
    rw [← Spec.map_comp]
    exact Over.w (Additive.toMul t))

noncomputable def project (h : V.D ≤ E) (x : G.RationalPoints) :
    Spec (.of L) ⟶ (V.over h).X.left :=
  pullback.lift (V.pt x) (Spec.map (CommRingCat.ofHom E.subtype)) (by
    rw [← Spec.map_comp]
    exact Over.w (Additive.toMul (V.equiv x)))

theorem project_fst (h : V.D ≤ E) (x : G.RationalPoints) :
    V.project h x ≫ V.forget h = V.pt x := pullback.lift_fst _ _ _

theorem project_snd (h : V.D ≤ E) (x : G.RationalPoints) :
    V.project h x ≫ (V.over h).X.hom = Spec.map (CommRingCat.ofHom E.subtype) :=
  pullback.lift_snd _ _ _

theorem project_ext (h : V.D ≤ E) {T : Scheme} {x y : T ⟶ (V.over h).X.left}
    (hf : x ≫ V.forget h = y ≫ V.forget h)
    (hs : x ≫ (V.over h).X.hom = y ≫ (V.over h).X.hom) : x = y :=
  pullback.hom_ext hf hs

theorem project_act (h : V.D ≤ E) (hk : E ≤ K) (σ : L ≃ₐ[K] L) (x : G.RationalPoints) :
    V.project h (V.act K σ x) =
      Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ V.project h x := by
  apply V.project_ext h
  · rw [V.project_fst, Category.assoc, V.project_fst, V.pt_act (h.trans hk)]
  · have he : CommRingCat.ofHom E.subtype ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom =
        CommRingCat.ofHom E.subtype := by
      ext z
      exact σ.commutes (Subfield.inclusion hk z)
    rw [V.project_snd, Category.assoc, V.project_snd, ← Spec.map_comp, he]

/-- A closed set given by pullback from a field of definition inside K. -/
def closedOver (K : Subfield L) : Set (Set G.RationalPoints) :=
  {X | IsClosed X ∧ ∃ (E : Subfield L) (_ : E ≤ K) (h : V.D ≤ E)
    (Z : Set (V.over h).X.left), IsClosed Z ∧
      ∀ x, x ∈ X ↔ V.project h x (IsLocalRing.closedPoint L) ∈ Z}

theorem closedOver_mono (hk : E ≤ K) : V.closedOver E ⊆ V.closedOver K := by
  rintro X ⟨hc, D, hd, he, Z, hz, hr⟩
  exact ⟨hc, D, hd.trans hk, he, Z, hz, hr⟩

theorem act_closedOver (σ : L ≃ₐ[K] L) (X : Set G.RationalPoints)
    (hx : X ∈ V.closedOver K) : V.act K σ '' X = X := by
  obtain ⟨_, E, hk, h, Z, _, hz⟩ := hx
  have hi (x : G.RationalPoints) : V.act K σ x ∈ X ↔ x ∈ X := by
    rw [hz, hz, V.project_act h hk]
    exact iff_of_eq (congrArg (fun z => V.project h x z ∈ Z) (Subsingleton.elim _ _))
  ext y
  obtain ⟨x, rfl⟩ := (V.act K σ).surjective y
  constructor
  · rintro ⟨z, hz', he⟩
    exact he ▸ (hi z).mpr hz'
  · intro hy
    exact ⟨x, (hi x).mp hy, rfl⟩

/-- A morphism on the two K-models which recovers the given map on
every geometric point, as an equality of morphisms out of Spec L. -/
def definedHom (K : Subfield L) (f : SemiabelianVariety.Hom G H) : Prop :=
  ∃ (h : V.D ≤ K) (h' : W.D ≤ K) (g : V.over h ⟶ W.over h'),
    ∀ x, V.project h x ≫ g.hom.hom.left = W.project h' (SemiabelianVariety.mapPoints f x)

theorem project_on_rational (h : V.D ≤ E) (he : E ≤ K) (x : G.RationalPoints)
    (hx : x ∈ V.rational K) :
    ∃ t : Spec (.of K) ⟶ (V.over h).X.left,
      t ≫ (V.over h).X.hom = Spec.map (CommRingCat.ofHom (Subfield.inclusion he)) ∧
      V.project h x = Spec.map (CommRingCat.ofHom K.subtype) ≫ t := by
  obtain ⟨s, hs⟩ := (V.rational_iff (h.trans he) x).mp hx
  let t := V.overPoint h (Subfield.inclusion he) s
  have ht : t ≫ (V.over h).X.hom =
      Spec.map (CommRingCat.ofHom (Subfield.inclusion he)) := pullback.lift_snd _ _ _
  have hs' : t ≫ V.forget h = s.arrow := pullback.lift_fst _ _ _
  refine ⟨t, ht, V.project_ext h ?_ ?_⟩
  · rw [V.project_fst, Category.assoc, hs', hs]
  · rw [V.project_snd, Category.assoc, ht, ← Spec.map_comp]; rfl

theorem hom_rat {f : SemiabelianVariety.Hom G H} (hf : V.definedHom W E f) (he : E ≤ K)
    (x : G.RationalPoints) (hx : x ∈ V.rational K) :
    SemiabelianVariety.mapPoints f x ∈ W.rational K := by
  obtain ⟨h, h', g, hg⟩ := hf
  obtain ⟨t, ht, heq⟩ := V.project_on_rational h he x hx
  let y := t ≫ g.hom.hom.left ≫ W.forget h'
  have hy : y ≫ W.model.X.hom = Spec.map
      (CommRingCat.ofHom (Subfield.inclusion (h'.trans he))) := by
    unfold y
    rw [Category.assoc, Category.assoc, W.forget_comm, ← Category.assoc g.hom.hom.left,
      Over.w, ← Category.assoc, ht, ← Spec.map_comp]
    rfl
  let z : PointsAt W.model (Subfield.inclusion (h'.trans he)) := Additive.ofMul (Over.homMk y hy)
  apply (W.rational_iff (h'.trans he) _).mpr
  refine ⟨z, ?_⟩
  change W.pt _ = Spec.map (CommRingCat.ofHom K.subtype) ≫ t ≫ g.hom.hom.left ≫ W.forget h'
  rw [← W.project_fst h', ← hg, heq, Category.assoc, Category.assoc]

end FieldModel
end OrdinaryML.Honest
