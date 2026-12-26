-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.LevelComparison

/-!
# The completion of a given model and its kernel of reduction

At each level use actual sections of the spread model, reducing to the
identity on Spec k. In parameters [Z, §2.6] the multiplication is given
by the formal group law of this model. Only this law, with its own
first two kernel ideals, enters the one-slope calculation.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj

namespace OrdinaryML.Honest
open SemiabelianVariety

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
  {B : Type} [CommRing B]

/-- A section over the n-th DVR, with structural map through the arc ρ. -/
noncomputable def levelBase (ρ : B →+* PowerSeries k) (n : ℕ) : Over (Spec (.of B)) :=
  Over.mk (Spec.map (CommRingCat.ofHom
    ((PowerSeries.expand (Fintype.card k ^ n) (pow_ne_zero n Fintype.card_ne_zero)).toRingHom.comp
      ρ)))

noncomputable def LevelSection (ρ : B →+* PowerSeries k) (M : GroupScheme B) (n : ℕ) :=
  Additive (levelBase ρ n ⟶ M.X)

noncomputable instance (ρ : B →+* PowerSeries k) (M : GroupScheme B) (n : ℕ) :
    AddGroup (LevelSection ρ M n) :=
  inferInstanceAs (AddGroup (Additive (levelBase ρ n ⟶ M.X)))

variable {ρ : B →+* PowerSeries k} {M : GroupScheme B}

def ReducesToZero {n : ℕ} (s : LevelSection ρ M n) : Prop :=
  Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k)) ≫ (Additive.toMul s).left =
  Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k)) ≫
    (Additive.toMul (0 : LevelSection ρ M n)).left

/-- Smooth parameters at the identity, evaluated over complete local rings
[Z, Prop. 2.45 and the paragraph after 2.47]. The input is for the
varying law, with the multiplication pulled back from the actual scheme. -/
structure ModelParameters (ρ : B →+* PowerSeries k) (M : GroupScheme B) {d : ℕ}
    (Φ : FormalGroupLaw k (Fin d)) (Ψ : FormalGroupLaw (PowerSeries k) (Fin d)) where
  sectionAt : ∀ n, FormalPointsR Φ → LevelSection ρ M n
  unique : ∀ n, Function.Injective (sectionAt n)
  range : ∀ n (s : LevelSection ρ M n), s ∈ Set.range (sectionAt n) ↔ ReducesToZero s
  sum : ∀ n (x y z : FormalPointsR Φ), (∀ i, z.val i = lawValue Ψ n x y i) →
    sectionAt n z = sectionAt n x + sectionAt n y
  natural : ∀ n x, (Additive.toMul (sectionAt (n + 1) (FormalPointsR.frobR Φ x))).left =
    Spec.map (CommRingCat.ofHom
      ((PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero).toRingHom : PowerSeries k →+* PowerSeries k)) ≫
        (Additive.toMul (sectionAt n x)).left

variable {E : Type} [Field E] {A : SemiabelianVariety E}

/-- View a geometric point of the generic fibre as a morphism into the
model. This forgets only the known map to Spec E. -/
noncomputable def modelPoint {e : B →+* E}
    (i : GroupScheme.baseChange e M ≅ A.toGroupScheme) (x : A.RationalPoints) :
    Spec (.of E) ⟶ M.X.left :=
  (Additive.toMul x ≫ i.inv.hom.hom).left ≫
    pullback.fst M.X.hom (Spec.map (CommRingCat.ofHom e))

theorem modelPoint_injective {e : B →+* E}
    (i : GroupScheme.baseChange e M ≅ A.toGroupScheme) :
    Function.Injective (modelPoint (A := A) i) := by
  intro x y h
  have h' : Additive.toMul x ≫ i.inv.hom.hom = Additive.toMul y ≫ i.inv.hom.hom := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact h
    · exact (Over.w _).trans (Over.w _).symm
  have he := congrArg (fun f => f ≫ i.hom.hom.hom) h'
  have hi : i.inv.hom.hom ≫ i.hom.hom.hom = 𝟙 A.toGroupScheme.X :=
    congrArg (fun f => f.hom.hom) i.inv_hom_id
  simp only [Category.assoc, hi, Category.comp_id] at he
  exact he

variable {G : SemiabelianVariety (LocalKbar k)} {I : IntegralModel G.RationalPoints}

/-- Presentation of integral points as the union of the levels, with
restriction to the generic and closed fibres. Injectivity at one level
is separatedness. -/
structure ModelLevels (p : ℕ) [Fact p.Prime] [CharP k p] (ρ : B →+* PowerSeries k)
    (M : GroupScheme B) {G : SemiabelianVariety (LocalKbar k)}
    (i : GroupScheme.baseChange ((ιR p k 0).comp ρ) M ≅ G.toGroupScheme)
    (I : IntegralModel G.RationalPoints) where
  incl : ∀ n, LevelSection ρ M n →+ I.integral
  separated : ∀ n, Function.Injective (incl n)
  union : ∀ y : I.integral, ∃ n s, incl n s = y
  closed : ∀ n s, I.red (incl n s) = 0 ↔ ReducesToZero s
  generic : ∀ n s, modelPoint (A := G) i (incl n s).val =
    Spec.map (CommRingCat.ofHom (ιR p k n)) ≫ (Additive.toMul s).left

end OrdinaryML.Honest
