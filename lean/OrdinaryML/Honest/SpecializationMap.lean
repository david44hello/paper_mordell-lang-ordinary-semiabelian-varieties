-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GermEvaluation

/-!
# A projection of the transported group of perfect points

Restriction of scalars at the generic point gives a unique section over
the perfect closure of the factor's coefficient field. Extend it to the
local algebraic closure. The image of a section germ is integral because
the very same germ can be evaluated over the level-zero valuation ring.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry
namespace OrdinaryML.Honest
open SemiabelianVariety

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    {B : Type} [CommRing B] {M : GroupScheme B} {ρ : B →+* PowerSeries k}

/-- Usual descriptions of integral and perfect points on a local
model. The final field is the image of Spec of the perfect closure. -/
structure LocalPointModel (p : ℕ) [Fact p.Prime] [CharP k p]
    (M : GroupScheme B) (ρ : B →+* PowerSeries k) where
  G : SemiabelianVariety (LocalKbar k)
  fibre : PointFibre M ((ιR p k 0).comp ρ) G
  I : IntegralModel G.RationalPoints
  levels : ModelLevels p ρ M (G := G) fibre.iso I
  perfect : ∀ x, x ∈ I.perfect ↔ ∃ y : Spec (.of (KInf p k)) ⟶ M.X.left,
    (fibre.equiv x).arrow = Spec.map (CommRingCat.ofHom (KInf p k).subtype) ≫ y

namespace LocalPointModel
variable (N : LocalPointModel p M ρ)

theorem fromRing (x : N.G.RationalPoints) (s : PointsAt M ρ)
    (he : (N.fibre.equiv x).arrow =
      Spec.map (CommRingCat.ofHom (ιR p k 0)) ≫ s.arrow) : x ∈ N.I.integral := by
  have hz : ((PowerSeries.expand (Fintype.card k ^ 0)
      (pow_ne_zero 0 Fintype.card_ne_zero)).toRingHom.comp ρ) = ρ := by simp
  let t : LevelSection ρ M 0 := Additive.ofMul (Over.homMk s.arrow (by
    change s.arrow ≫ M.X.hom = Spec.map (CommRingCat.ofHom
      ((PowerSeries.expand (Fintype.card k ^ 0) (pow_ne_zero 0 Fintype.card_ne_zero)).toRingHom.comp ρ))
    rw [hz]
    exact Over.w (Additive.toMul s)))
  have hi : (N.levels.incl 0 t).val = x := by
    apply modelPoint_injective (A := N.G) N.fibre.iso
    rw [N.levels.generic, ← N.fibre.realizes, he]
    rfl
  exact hi ▸ (N.levels.incl 0 t).property

end LocalPointModel

variable {L : Type} [Field L] [CharP L p] {K : Subfield L}
    {A H : SemiabelianVariety L} {D : Type} [Fintype D] {U : FunctionRing p K}
    {z : D → A.RationalPoints} {O : FactorSpread U.j A z}
    {P : Spread p K} {S : FunctionRing.Placement U P O.denominator} {a : Arc P}

namespace LocalBranch
variable (b : LocalBranch O S a)
    (N : LocalPointModel p O.model (ringMap S a))
    {V : FieldModel H} {h : V.D ≤ K} {f : Hom H A} (hg : O.Projection V h f)

noncomputable def specialize : V.rational (perfSub K) →+ N.G.RationalPoints :=
  O.fibre.transport N.fibre (perfSub U.coeff).subtype O.generic_compat b.e b.square
    ((mapPoints f).comp (V.rational (perfSub K)).subtype) (O.projected hg)

theorem reflect {x y : V.rational (perfSub K)}
    (he : b.specialize N hg x = b.specialize N hg y) : mapPoints f x.val = mapPoints f y.val :=
  O.fibre.reflect N.fibre (perfSub U.coeff).subtype O.generic_compat b.e b.square
    ((mapPoints f).comp (V.rational (perfSub K)).subtype) (O.projected hg) he

theorem perfect (x : V.rational (perfSub K)) : b.specialize N hg x ∈ N.I.perfect := by
  let y := (O.projected hg x).choose
  let e := b.e.codRestrict (KInf p P.k) b.finiteLevel
  refine (N.perfect _).mpr ⟨Spec.map (CommRingCat.ofHom e) ≫ y.arrow, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg PointsAt.arrow
    (O.fibre.evaluate N.fibre (perfSub U.coeff).subtype O.generic_compat b.e b.square
      ((mapPoints f).comp (V.rational (perfSub K)).subtype) (O.projected hg) x)

theorem integral (x : V.rational (perfSub K)) (d : D) (hd : z d = mapPoints f x.val) :
    b.specialize N hg x ∈ N.I.integral := by
  apply N.fromRing _ (O.restrictPoint (S.intoSeries a) (S.invert a) d)
  have hsec : PointsAt.extend (perfSub U.coeff).subtype O.generic_compat (O.overPerfect d) =
      O.fibre.equiv (((mapPoints f).comp (V.rational (perfSub K)).subtype) x) := by
    rw [O.overPerfect_eq, hd]; rfl
  exact (congrArg PointsAt.arrow
    (O.fibre.section_eq N.fibre (perfSub U.coeff).subtype O.generic_compat b.e b.square
      ((mapPoints f).comp (V.rational (perfSub K)).subtype) (O.projected hg) x _ hsec)).trans
    (b.commute d)

end LocalBranch
end OrdinaryML.Honest
