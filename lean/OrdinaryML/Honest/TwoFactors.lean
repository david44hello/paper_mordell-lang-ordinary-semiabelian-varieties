-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.SpecializationMap
public import OrdinaryML.Honest.LocalGeometry

/-! # Assemble the two diagrams and transport a group of points -/
@[expose] public section
open CategoryTheory AlgebraicGeometry

namespace OrdinaryML.Honest
open SemiabelianVariety

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [CharP L p] [IsAlgClosed L]
    {F : GroupFacts p L} {K : Subfield L} {A C : SemiabelianVariety L}
    {V : FieldModel (F.prod A C)} {S : Finset (V.rational (perfSub K))}

/-- Geometry on the two original affine bases. The projection maps
descend individually. No local fibre or point transport is part of
this record. -/
structure TwoFactors (F : GroupFacts p L) (K : Subfield L)
    (A C : SemiabelianVariety L) (V : FieldModel (F.prod A C))
    (S : Finset (V.rational (perfSub K))) where
  base : V.D ≤ K
  U : FunctionRing p K
  W : FunctionRing p K
  O : FactorSpread U.j A (fun d : S => mapPoints F.fst d.val.val)
  T : FactorSpread W.j C (fun d : S => mapPoints F.snd d.val.val)
  ordinary : GoodOrdinaryOver p O.model
  constant : ConstantOver p T.model
  fst : O.Projection V base F.fst
  snd : T.Projection V base F.snd
  chart : FunctionRing.Joint O T

namespace TwoFactors
variable (q : TwoFactors F K A C V S)
noncomputable abbrev arc := q.chart.spread.chosen
abbrev k := q.chart.spread.k
noncomputable abbrev ρ := LocalBranch.ringMap q.chart.first q.arc
noncomputable abbrev τ := LocalBranch.ringMap q.chart.second q.arc

/-- Geometric special fibre of the actual abelian scheme at the selected
place. Evaluating the good-open condition here requires no new choice
of a good arc. -/
def OrdinaryReduction : Prop :=
    ∃ (t : ℕ) (B : GroupScheme (Localization.Away q.O.a))
      (i : GroupScheme.splitTorus _ t ⟶ q.O.model) (π : q.O.model ⟶ B),
        Smooth B.X.hom ∧ IsProper B.X.hom ∧ Smooth π.hom.hom.left ∧
        Surjective π.hom.hom.left ∧
        IsPullback i.hom.hom (CartesianMonoidalCategory.toUnit _) π.hom.hom
          (MonObj.one (X := B.X)) ∧
        ∃ V₀ : AbelianVariety (LocalKbar q.k), Nonempty (GroupScheme.baseChange
          ((ιR p q.k 0).comp (PowerSeries.C.comp (PowerSeries.constantCoeff.comp q.ρ))) B ≅
          .mk V₀.toOver) ∧ V₀.IsOrdinary p

theorem specialOrdinary : q.OrdinaryReduction := by
  obtain ⟨_, _, _, _, t, B, i, π, hs, hp, hπ, ht, he, ho⟩ := q.ordinary
  exact ⟨t, B, i, π, hs, hp, hπ, ht, he, ho _ _⟩

end TwoFactors

/-- The ordinary and constant models at one place and the local
product operations. -/
structure LocalFactors (q : TwoFactors F K A C V S) where
  B : LocalProducts (LocalKbar q.k)
  N : LocalPointModel p q.O.model q.ρ
  R : LocalPointModel p q.T.model q.τ

namespace LocalFactors
variable {q : TwoFactors F K A C V S} (w : LocalFactors q)

noncomputable def first : V.rational (perfSub K) →+ w.N.G.RationalPoints :=
  (q.chart.first.branch q.arc).specialize w.N q.fst

noncomputable def second : V.rational (perfSub K) →+ w.R.G.RationalPoints :=
  (q.chart.second.branch q.arc).specialize w.R q.snd

noncomputable def ψ : V.rational (perfSub K) →+ (w.B.prod w.N.G w.R.G).RationalPoints :=
  ((mapPoints w.B.inl).comp w.first) + ((mapPoints w.B.inr).comp w.second)

theorem fst (x : V.rational (perfSub K)) : mapPoints w.B.fst (w.ψ x) = w.first x := by
  simp only [ψ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add,
    w.B.hom_fst_inl, w.B.hom_fst_inr, add_zero]

theorem snd (x : V.rational (perfSub K)) : mapPoints w.B.snd (w.ψ x) = w.second x := by
  simp only [ψ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add,
    w.B.hom_snd_inl, w.B.hom_snd_inr, zero_add]

theorem injective : Function.Injective w.ψ := by
  intro x y e
  have hf : w.first x = w.first y := by rw [← w.fst, ← w.fst, e]
  have hs : w.second x = w.second y := by rw [← w.snd, ← w.snd, e]
  have h₁ := (q.chart.first.branch q.arc).reflect w.N q.fst (x := x) (y := y) hf
  have h₂ := (q.chart.second.branch q.arc).reflect w.R q.snd (x := x) (y := y) hs
  apply Subtype.ext
  exact (F.hom_inl_add_inr x.val).symm.trans
    ((congrArg₂ (· + ·) (congrArg (mapPoints F.inl) h₁)
      (congrArg (mapPoints F.inr) h₂)).trans (F.hom_inl_add_inr y.val))

theorem rationalPoints (x : V.rational (perfSub K)) :
    mapPoints w.B.fst (w.ψ x) ∈ w.N.I.perfect ∧ mapPoints w.B.snd (w.ψ x) ∈ w.R.I.perfect := by
  rw [w.fst, w.snd]
  exact ⟨(q.chart.first.branch q.arc).perfect w.N q.fst x,
    (q.chart.second.branch q.arc).perfect w.R q.snd x⟩

theorem integral_sections : ∀ x ∈ S, w.ψ x ∈ PairReduction.integral w.B w.N.I w.R.I := by
  intro x hx
  let d : S := ⟨x, hx⟩
  constructor
  · change mapPoints w.B.fst (w.ψ x) ∈ w.N.I.integral
    rw [w.fst]
    exact (q.chart.first.branch q.arc).integral w.N q.fst x d rfl
  · change mapPoints w.B.snd (w.ψ x) ∈ w.R.I.integral
    rw [w.snd]
    exact (q.chart.second.branch q.arc).integral w.R q.snd x d rfl

end LocalFactors
end OrdinaryML.Honest
