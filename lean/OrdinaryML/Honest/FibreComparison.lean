-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.LocalGeometry
public import OrdinaryML.Honest.FibreCoordinates
public import OrdinaryML.Honest.LocalScheme
public import OrdinaryML.Proofs.Prop61

/-! # The formal chart, its Frobenius polynomial and torsion-freeness -/
@[expose] public section

open Polynomial CategoryTheory
namespace OrdinaryML.Honest
open SemiabelianVariety

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k]

namespace FibreCoordinates
variable {B : LocalProducts (LocalKbar k)} {A C : SemiabelianVariety (LocalKbar k)}
    {I : IntegralModel A.RationalPoints} {J : IntegralModel C.RationalPoints}
    {R : Type} [CommRing R] {ρ : R →+* PowerSeries k} {M : GroupScheme R}
    {i : GroupScheme.baseChange ((ιR p k 0).comp ρ) M ≅ A.toGroupScheme}
    {levels : ModelLevels p ρ M (G := A) i I}
    (T : FibreCoordinates p k B A C I J ρ M i levels)

noncomputable def ordinary : FormalPointsInf T.kernels.special ≃+ I.formal :=
  levels.identify T.parameters (T.change T.kernels.singleSlope)

noncomputable def identify : FormalPointsInf T.Φ ≃+ I.formal × J.formal :=
  (FormalPointsInf.projections T.productLaw).trans (AddEquiv.prodCongr T.ordinary T.constant)

noncomputable def chart : ConstantFormalChart p k T.Φ (B.prod A C) :=
  T.affine.toChart
    ((PairReduction.injective B I J).comp T.identify.injective)

theorem reduction (x : PairReduction.integral B I J) :
    PairReduction.red B I J x = 0 ↔ x.val ∈ Set.range T.chart.emb :=
  PairReduction.kernel B I J T.identify x

theorem frobenius :
    ∃ P : ℤ[X], P.Monic ∧
      (∀ ζ : ℂ, aeval ζ P = 0 →
        ‖ζ‖ = (Fintype.card k : ℝ) ∨ ‖ζ‖ ^ 2 = (Fintype.card k : ℝ)) ∧
      aeval (show AddMonoid.End T.chart.toLocalModel.FP from
        T.chart.toLocalModel.frob.toAddMonoidHom) P = 0 := by
  obtain ⟨P, hm, hr, hP⟩ := T.polynomial
  refine ⟨P, hm, hr, ?_⟩
  change aeval (show AddMonoid.End (FormalPointsInf T.Φ) from
    FormalPointsInf.frobInf.toAddMonoidHom) P = 0
  ext x
  apply T.inj
  rw [AddMonoid.End.zero_apply, map_zero,
    SAWorld.aeval_intertwine T.ι _ (show AddMonoid.End T.Gk.RationalPoints from
      mapPoints T.φ) T.commute, hP, AddMonoid.End.zero_apply]

theorem torsionFree (x : T.chart.toLocalModel.FP) (n : ℕ) (hn : n ≠ 0)
    (hx : n • x = 0) : x = 0 := by
  obtain ⟨_, hm, _, hP⟩ := T.frobenius
  exact Chart.torsion_free_of_monic T.chart.toLocalModel hm hP x n hn hx

end FibreCoordinates
end OrdinaryML.Honest
