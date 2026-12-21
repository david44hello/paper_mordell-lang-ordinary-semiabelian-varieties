-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Proofs.LocalCharts
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Compact parameters and open congruences for an integral module

Present the module as a quotient of a finite power of the p-adic integers.
An injective endomorphism has torsion cokernel, so the cosets of its image
pull back to open sets of parameters. No freeness assumption is necessary.
-/

open Filter Topology
open scoped PowerSeries.WithPiTopology

namespace OrdinaryML.Chart

variable {p : ℕ} [Fact p.Prime]

private theorem covers {D : Type} [AddCommGroup D] [Module ℤ_[p] D] [Module.Finite ℤ_[p] D]
    (f : D →ₗ[ℤ_[p]] D) (hf : Function.Injective f) :
    ∃ a : ℤ_[p], a ≠ 0 ∧ ∀ x : D, a • x ∈ LinearMap.range f := by
  have h := Module.finrank_quotient_add_finrank_le (LinearMap.range f)
  rw [← (LinearEquiv.ofInjective f hf).finrank_eq] at h
  have ht : Module.IsTorsion ℤ_[p] (D ⧸ LinearMap.range f) :=
    Module.finrank_eq_zero_iff_isTorsion.mp (by omega)
  obtain ⟨a, ha, hne⟩ := Submodule.annihilator_top_inter_nonZeroDivisors ht
  refine ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp hne, fun x => ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
  exact Submodule.mem_annihilator.mp ha _ Submodule.mem_top

private theorem small_scalar {a : ℤ_[p]} (ha : a ≠ 0) (x : ℤ_[p]) :
    ∀ᶠ y in 𝓝 x, a ∣ y - x := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hδ : 0 < (p : ℝ) ^ (-(a.valuation : ℤ)) := zpow_pos hp _
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  rw [Metric.mem_ball, dist_eq_norm_sub] at hy
  have hd := Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp hy.le)
  refine dvd_trans ?_ hd
  refine ⟨↑(PadicInt.unitCoeff ha)⁻¹, ?_⟩
  conv_rhs => lhs; rw [PadicInt.unitCoeff_spec ha]
  rw [mul_comm (↑(PadicInt.unitCoeff ha) : ℤ_[p]), mul_assoc, Units.mul_inv, mul_one]

public theorem small_parameters {n : ℕ} {a : ℤ_[p]} (ha : a ≠ 0) (x : Fin n → ℤ_[p]) :
    ∀ᶠ y in 𝓝 x, ∃ t : Fin n → ℤ_[p], y - x = a • t := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, a ∣ y i - x i := by
    rw [eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually (small_scalar ha (x i))
  filter_upwards [h] with y hy
  choose t ht using hy
  exact ⟨t, funext ht⟩

variable {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt]
    (Λ : LocalModel p k Pt)

/-- Integer scalar compatibility passes to the p-adic integers in coordinates. -/
public theorem frob_smul {x : Λ.FP} (hx : x ∈ Λ.PR) (r : ℤ_[p]) :
    Λ.frob (r • x) = r • Λ.frob x := by
  have hc := Λ.continuous_coord_smul _ hx
  have h₁ : Continuous fun t : ℤ_[p] => Λ.coord (Λ.frob (t • x)) := by
    simp_rw [Λ.coord_frob _ (Λ.PR.smul_mem _ hx)]
    exact continuous_pi fun i => ((continuous_apply i).comp hc).pow _
  have h₂ := Λ.continuous_coord_smul _ (Λ.frob_mem _ hx)
  have he := PadicInt.denseRange_natCast.equalizer h₁ h₂ (by
    funext m
    simp only [Function.comp_apply, Nat.cast_smul_eq_nsmul, map_nsmul])
  exact Λ.coord_injOn (Λ.frob_mem _ (Λ.PR.smul_mem _ hx))
    (Λ.PR.smul_mem _ (Λ.frob_mem _ hx)) (congrFun he r)

variable (M : Submodule ℤ_[p] Λ.FP) (hMR : M ≤ Λ.PR) (hFM : ∀ x ∈ M, Λ.frob x ∈ M)

include hMR hFM in
public theorem covers_iter [Module.Finite ℤ_[p] M] (b : ℕ) :
    ∃ a : ℤ_[p], a ≠ 0 ∧ ∀ x : M, ∃ y : M, (⇑Λ.frob)^[b] y = (↑(a • x) : Λ.FP) := by
  let f : M →ₗ[ℤ_[p]] M :=
    { toFun := fun x => ⟨Λ.frob x, hFM _ x.2⟩
      map_add' := fun x y => Subtype.ext (map_add Λ.frob (x : Λ.FP) y)
      map_smul' := fun r x => Subtype.ext (frob_smul Λ (hMR x.2) r) }
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (Λ.frob.injective (congrArg Subtype.val h))
  have hb (x : M) : (↑((f ^ b) x) : Λ.FP) = (⇑Λ.frob)^[b] x := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  have hi : Function.Injective ⇑(f ^ b) := by
    rw [Module.End.coe_pow]
    exact hf.iterate b
  obtain ⟨a, ha, h⟩ := covers (f ^ b) hi
  refine ⟨a, ha, fun x => ?_⟩
  obtain ⟨y, hy⟩ := h x
  exact ⟨y, (hb y).symm.trans (congrArg Subtype.val hy)⟩

public theorem continuous_coord_add {B : Type} [TopologicalSpace B]
    {x y : B → Λ.FP} (hx : ∀ b, x b ∈ Λ.PR) (hy : ∀ b, y b ∈ Λ.PR)
    (cx : Continuous fun b => Λ.coord (x b)) (cy : Continuous fun b => Λ.coord (y b)) :
    Continuous fun b => Λ.coord (x b + y b) := by
  simp_rw [Λ.coord_add _ (hx _) _ (hy _)]
  apply continuous_pi
  intro i
  apply continuous_subst_tuple (fun b => Sum.elim (Λ.coord (x b)) (Λ.coord (y b)))
  · intro b j
    cases j with
    | inl j => exact Λ.constantCoeff_coord _ (hx b) j
    | inr j => exact Λ.constantCoeff_coord _ (hy b) j
  · intro j
    cases j with
    | inl j => exact (continuous_apply j).comp cx
    | inr j => exact (continuous_apply j).comp cy

include hMR in
public theorem continuous_params {n : ℕ} (P : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] M) :
    Continuous fun t => Λ.coord (P t) := by
  let b := Pi.basisFun ℤ_[p] (Fin n)
  have hsum (s : Finset (Fin n)) :
      Continuous fun t : Fin n → ℤ_[p] => Λ.coord (P (∑ i ∈ s, t i • b i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi, map_add, Submodule.coe_add]
      refine continuous_coord_add Λ (fun _ => hMR (P _).2) (fun _ => hMR (P _).2) ?_ ih
      simp_rw [map_smul, Submodule.coe_smul_of_tower]
      exact (Λ.continuous_coord_smul _ (hMR (P (b i)).2)).comp (continuous_apply i)
  have hb (t : Fin n → ℤ_[p]) : ∑ i, t i • b i = t := b.sum_repr t
  simpa only [hb] using hsum Finset.univ

end OrdinaryML.Chart
