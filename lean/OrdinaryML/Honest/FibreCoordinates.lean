-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.LocalGeometry
public import OrdinaryML.Honest.PairReduction
public import OrdinaryML.Honest.ReductionKernel
public import OrdinaryML.Honest.ProductPoints

/-!
# Trivialization and the formal chart used in Proposition 6.1

Use the one-slope comparison over the original discrete valuation ring on
the ordinary factor only. The second factor already has a constant model.
The comparison on points is applied to each of the two projections of
the completion of the special fibre.
-/
@[expose] public section

open Polynomial CategoryTheory
namespace OrdinaryML.Honest
open SemiabelianVariety

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k]

/-- The evaluation maps furnished by the formal completions on the two
factors. The coordinate law Φ is that of the whole special fibre. -/
structure FibreCoordinates (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k]
    (B : LocalProducts (LocalKbar k)) (A C : SemiabelianVariety (LocalKbar k))
    (I : IntegralModel A.RationalPoints) (J : IntegralModel C.RationalPoints)
    {R : Type} [CommRing R] (ρ : R →+* PowerSeries k) (M : GroupScheme R)
    (i : GroupScheme.baseChange ((ιR p k 0).comp ρ) M ≅ A.toGroupScheme)
    (levels : ModelLevels p ρ M (G := A) i I) where
  kernels : OrdinaryKernels p k A
  constantDim : ℕ
  constantDimension : topologicalKrullDim C.toGroupScheme.X.left = (constantDim : ℕ)
  constantLaw : FormalGroupLaw k (Fin constantDim)
  parameters : ModelParameters ρ M kernels.special kernels.law
  /-- [Z, Props. 4.10–4.11] in coordinates over R, using Definition 4.1
  with one step and s = r = 1 on the completion of M along the arc. -/
  change : kernels.Jp = kernels.JF → IntegralChange kernels.special kernels.law
  /-- Evaluation for a model obtained by extension of constants. -/
  constant : FormalPointsInf constantLaw ≃+ J.formal
  Φ : FormalGroupLaw k (Fin (kernels.dimension + constantDim))
  /-- The two blocks of parameters on the product special fibre. -/
  productLaw : Φ.F = FormalData.prodLaw kernels.special.F constantLaw.F
  /-- Restriction of regular functions to the completed coordinate ring,
  compatible with evaluation of a point in the affine neighbourhood. -/
  affine : AffineEvaluation p
    ((PairReduction.embed B I J).comp
      ((FormalPointsInf.projections productLaw).trans (AddEquiv.prodCongr
        (levels.identify parameters (change kernels.singleSlope)) constant)).toAddMonoidHom)
  /-- Special fibre over the algebraic closure and its q-Frobenius.
  The polynomial and root bound are [GM, Fact 3.1]. -/
  Gk : SemiabelianVariety (LocalKbar k)
  φ : Hom Gk Gk
  polynomial : ∃ P : ℤ[X], P.Monic ∧
    (∀ ζ : ℂ, aeval ζ P = 0 →
      ‖ζ‖ = (Fintype.card k : ℝ) ∨ ‖ζ‖ ^ 2 = (Fintype.card k : ℝ)) ∧
    aeval (show AddMonoid.End Gk.RationalPoints from mapPoints φ) P = 0
  ι : FormalPointsInf Φ →+ Gk.RationalPoints
  inj : Function.Injective ι
  commute : ∀ x, ι (FormalPointsInf.frobInf x) = mapPoints φ (ι x)

end OrdinaryML.Honest
