-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The ordinary kernel calculation and affine charts over a complete local ring
-/

@[expose] public section
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry

namespace OrdinaryML.Honest
open SemiabelianVariety

/-- For two finite flat closed subschemes of the same rank over the local base,
a closed inclusion is an equality. We use the contravariant quotient map. -/
theorem ideal_eq_of_equal_rank (R : Type) [CommRing R] {A : Type} [CommRing A] [Algebra R A]
    {I J : Ideal A} [Module.Finite R (A ⧸ I)] [Module.Finite R (A ⧸ J)]
    [Module.Free R (A ⧸ I)] [Module.Free R (A ⧸ J)]
    (h : I ≤ J) (hr : Module.finrank R (A ⧸ I) = Module.finrank R (A ⧸ J)) : I = J := by
  let f := Ideal.Quotient.factorₐ R h
  have hi := (OrzechProperty.bijective_of_surjective_of_finrank_le f.toLinearMap
    (Ideal.Quotient.factor_surjective h) hr.le).injective
  refine le_antisymm h fun x hx => (Ideal.Quotient.eq_zero_iff_mem).mp (hi ?_)
  change f (Ideal.Quotient.mk I x) = f 0
  rw [map_zero]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
variable [TopologicalSpace k] [DiscreteTopology k] {g : ℕ} {Φ : FormalGroupLaw k (Fin g)}

/-- Coordinate series for multiplication by a natural number, formed by
iterating the given formal group law on its universal tuple. -/
noncomputable def FormalGroupLaw.multiple {R : Type} [CommRing R] {d : ℕ}
    (Ψ : FormalGroupLaw R (Fin d)) : ℕ → Fin d → MvPowerSeries (Fin d) R
  | 0 => fun _ => 0
  | n + 1 => fun i =>
    MvPowerSeries.subst (Sum.elim (Ψ.multiple n) MvPowerSeries.X) (Ψ.F i)

/-- Coordinate ideals of the first two kernels for the ordinary factor.
The formal parameters give rank p^(t+g) for Frobenius. The height of the
connected p-divisible group is t+g in the ordinary case (Chai–Oort,
§§10.6, 10.9–10.10, 10.23–10.24). Here only the first torsion level is used. -/
structure OrdinaryKernels (p : ℕ) (k : Type) [Field k]
    (A : SemiabelianVariety (LocalKbar k)) where
  dimension : ℕ
  genericDimension : topologicalKrullDim A.toGroupScheme.X.left = (dimension : ℕ)
  law : FormalGroupLaw (PowerSeries k) (Fin dimension)
  special : FormalGroupLaw k (Fin dimension)
  reduction : ∀ i, MvPowerSeries.map PowerSeries.constantCoeff (law.F i) = special.F i
  Jp : Ideal (MvPowerSeries (Fin dimension) (PowerSeries k))
  JF : Ideal (MvPowerSeries (Fin dimension) (PowerSeries k))
  multiplicationIdeal : Jp = Ideal.span (Set.range (law.multiple p))
  frobeniusIdeal : JF = Ideal.span (Set.range
    (fun i : Fin dimension => (MvPowerSeries.X i : MvPowerSeries (Fin dimension) (PowerSeries k)) ^ p))
  [finiteP : Module.Finite (PowerSeries k) (MvPowerSeries (Fin dimension) (PowerSeries k) ⧸ Jp)]
  [finiteF : Module.Finite (PowerSeries k) (MvPowerSeries (Fin dimension) (PowerSeries k) ⧸ JF)]
  [freeP : Module.Free (PowerSeries k) (MvPowerSeries (Fin dimension) (PowerSeries k) ⧸ Jp)]
  [freeF : Module.Free (PowerSeries k) (MvPowerSeries (Fin dimension) (PowerSeries k) ⧸ JF)]
  verschiebung : Jp ≤ JF
  height : Module.finrank (PowerSeries k) (MvPowerSeries (Fin dimension) (PowerSeries k) ⧸ Jp) = p ^ dimension
  parameters : Module.finrank (PowerSeries k) (MvPowerSeries (Fin dimension) (PowerSeries k) ⧸ JF) = p ^ dimension

attribute [instance] OrdinaryKernels.finiteP OrdinaryKernels.finiteF
  OrdinaryKernels.freeP OrdinaryKernels.freeF

omit [Fact p.Prime] [Fintype k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k] in
theorem OrdinaryKernels.singleSlope {A : SemiabelianVariety (LocalKbar k)} (d : OrdinaryKernels p k A) : d.Jp = d.JF :=
  ideal_eq_of_equal_rank (PowerSeries k) d.verschiebung (d.height.trans d.parameters.symm)

variable {G : SemiabelianVariety (LocalKbar k)}

/-- On a trivialized completion, evaluations of functions on the affine neighbourhood
give its points. No equation for closed subvarieties is part of these data. -/
structure AffineEvaluation (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {g : ℕ} {Φ : FormalGroupLaw k (Fin g)}
    {G : SemiabelianVariety (LocalKbar k)} (e : FormalPointsInf Φ →+ RationalPoints G) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra (PowerSeries k) A]
  [finiteType : Algebra.FiniteType (PowerSeries k) A]
  θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k)
  chart : Spec (.of (LocalKbar k ⊗[PowerSeries k] A)) ⟶ G.toGroupScheme.X.left
  evaluate : ∀ x, pointToScheme (e x) =
    chart (PrimeSpectrum.comap (evalFormal (p := p) θ x).toRingHom
      (IsLocalRing.closedPoint (LocalKbar k)))

attribute [instance] AffineEvaluation.ring AffineEvaluation.alg AffineEvaluation.finiteType

noncomputable def AffineEvaluation.toChart {e : FormalPointsInf Φ →+ RationalPoints G}
    (U : AffineEvaluation p e) (hi : Function.Injective e) : ConstantFormalChart p k Φ G where
  A := U.A
  θ := U.θ
  emb := e
  emb_injective := hi
  closed_cut_out := by
    intro X hX
    rw [isClosed_induced_iff] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal
      (U.chart ⁻¹' Y)).mp (hY.preimage U.chart.continuous)
    refine ⟨I, fun x => ?_⟩
    rw [Set.mem_preimage, U.evaluate]
    refine (Set.ext_iff.mp hI (PrimeSpectrum.comap (evalFormal (p := p) U.θ x).toRingHom
      (IsLocalRing.closedPoint (LocalKbar k)))).trans ?_
    rw [PrimeSpectrum.mem_zeroLocus]
    have hbot : (IsLocalRing.closedPoint (LocalKbar k)).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint _).isPrime.ne_top
    rw [PrimeSpectrum.comap_asIdeal, hbot]
    exact Iff.rfl

end OrdinaryML.Honest
