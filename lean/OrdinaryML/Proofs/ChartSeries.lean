-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! # Evaluation in one distinguished variable and substitution in the others -/

open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology
open MvPowerSeries

namespace OrdinaryML.Chart

variable {k σ : Type*} [CommRing k] [Finite σ] {d : ℕ}

/-- For finite tuples with coordinates continuous in the parameter and with zero
constant terms, truncate at the output degree to prove continuity of substitution. -/
public theorem continuous_subst_tuple [TopologicalSpace k] [DiscreteTopology k]
    {B : Type*} [TopologicalSpace B] (z : B → σ → PowerSeries k)
    (hz : ∀ b i, PowerSeries.constantCoeff (z b i) = 0)
    (hc : ∀ i, Continuous fun b => z b i) (f : MvPowerSeries σ k) :
    Continuous fun b => subst (z b) f := by
  have hp (p : MvPolynomial σ k) : Continuous fun b => MvPolynomial.aeval (z b) p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp only [MvPolynomial.aeval_C]; exact continuous_const
    | add p q ih jh => simp only [map_add]; exact ih.add jh
    | mul_X p i ih => simp only [map_mul, MvPolynomial.aeval_X]; exact ih.mul (hc i)
  apply continuous_pi
  intro x
  let n := x.degree + 1
  have hn : x.degree < n := Nat.lt_succ_self _
  change Continuous fun b => coeff x (subst (z b) f)
  have hx (b : B) : coeff x (subst (z b) f) =
      coeff x (MvPolynomial.aeval (z b) (truncTotal n f)) := by
    rw [← coeff_truncTotal _ hn,
      truncTotal_subst_eq_truncTotal_truncTotal_subst (a := z b) (hz b),
      coeff_truncTotal _ hn, subst_coe]
  simp_rw [hx]
  exact (WithPiTopology.continuous_coeff k x).comp (hp _)

/-- The variables after the first one are precisely the variables of
the coefficient ring. -/
private theorem tail_C (f : MvPowerSeries (Fin d) k) :
    (MvPowerSeries.finSuccEquiv k d).symm (PowerSeries.C f) =
      rename (Fin.succEmb d) f := by
  apply (MvPowerSeries.finSuccEquiv k d).injective
  rw [AlgEquiv.apply_symm_apply]
  ext n x
  rw [coeff_coeff_finSuccEquiv, PowerSeries.coeff_C]
  have hzero : (0 : Fin (d+1)) ∉ Set.range (Fin.succEmb d) := by simp
  by_cases hn : n = 0
  · subst n
    have h : x.cons 0 = x.embDomain (Fin.succEmb d) := by
      ext i
      cases i using Fin.cases with
      | zero => rw [Finsupp.cons_zero, Finsupp.embDomain_of_notMem_range _ _ _ hzero]
      | succ j =>
        change x.cons 0 j.succ = x.embDomain (Fin.succEmb d) (Fin.succEmb d j)
        rw [Finsupp.cons_succ, Finsupp.embDomain_apply_self]
    rw [ite_eq_left rfl, h, coeff_embDomain_rename]
  · rw [ite_eq_right hn, map_zero, coeff_rename_eq_zero]
    rintro ⟨y, hy⟩
    rw [← Finsupp.embDomain_eq_mapDomain] at hy
    have := congrArg (fun z => z 0) hy
    rw [Finsupp.embDomain_of_notMem_range _ _ _ hzero, Finsupp.cons_zero] at this
    exact hn this.symm

public theorem cons_zero {u : PowerSeries k} {z : Fin d → PowerSeries k}
    (hu : PowerSeries.constantCoeff u = 0) (hz : ∀ i, PowerSeries.constantCoeff (z i) = 0) :
    ∀ i, PowerSeries.constantCoeff ((Fin.cons u z : Fin (d+1) → PowerSeries k) i) = 0 := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using hu
  | succ j => simpa using hz j

/-- Substitute in all variables, or first split off the first variable
and use the finite convolution defining evalAt. -/
public theorem subst_split (f : MvPowerSeries (Fin (d+1)) k)
    {u : PowerSeries k} {z : Fin d → PowerSeries k}
    (hu : PowerSeries.constantCoeff u = 0) (hz : ∀ i, PowerSeries.constantCoeff (z i) = 0) :
    subst (Fin.cons u z : Fin (d+1) → PowerSeries k) f =
      evalAt u (fun i => PowerSeries.coeff i (MvPowerSeries.finSuccEquiv k d f)) z := by
  let w : Fin (d+1) → PowerSeries k := Fin.cons u z
  have hw : HasSubst w := hasSubst_of_constantCoeff_zero (cons_zero hu hz)
  let e := MvPowerSeries.finSuccEquiv k d
  let φ : PowerSeries (MvPowerSeries (Fin d) k) →ₐ[k] PowerSeries k :=
    (substAlgHom hw).comp e.symm.toAlgHom
  have hφ (g : PowerSeries (MvPowerSeries (Fin d) k)) :
      φ g = subst w (e.symm g) := substAlgHom_apply hw _
  have hX : φ PowerSeries.X = u := by
    rw [hφ, show e.symm PowerSeries.X = X 0 from
      e.symm_apply_eq.mpr finSuccEquiv_X_zero.symm, subst_X hw]
    exact Fin.cons_zero _ _
  have hC (g : MvPowerSeries (Fin d) k) : φ (PowerSeries.C g) = subst z g := by
    have ht : HasSubst ((X : Fin (d+1) → MvPowerSeries (Fin (d+1)) k) ∘ Fin.succEmb d) :=
      hasSubst_of_constantCoeff_zero (by simp)
    rw [hφ, show e.symm (PowerSeries.C g) = _ from tail_C g, rename_eq_subst,
      subst_comp_subst_apply ht hw]
    simp [subst_X hw, w]
  have he : subst w f = φ (e f) := by rw [hφ, AlgEquiv.symm_apply_apply]
  change subst w f = _
  rw [he]
  apply PowerSeries.ext
  intro n
  rw [evalAt, PowerSeries.coeff_mk]
  conv_lhs => rw [PowerSeries.eq_X_pow_mul_shift_add_trunc (n+1) (e f), map_add, map_mul,
    map_pow, hX, map_add]
  rw [PowerSeries.X_pow_dvd_iff.mp
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hu) (n+1)) _) n
      (Nat.lt_succ_self n), zero_add]
  have htr (m : ℕ) :
      φ ((PowerSeries.trunc m (e f) : Polynomial _) : PowerSeries _) =
        ∑ i ∈ Finset.range m, u ^ i * subst z (PowerSeries.coeff i (e f)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [PowerSeries.trunc_succ, Polynomial.coe_add, map_add, ih, Finset.sum_range_succ,
        Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow, map_mul, hC, map_pow, hX,
        mul_comm (subst z _)]
  rw [htr, map_sum]

/-- For a coefficient field of order q, substitution of t^(q^m)
acts on a one-variable series by raising it to the q^m power. -/
public theorem power_subst {K : Type*} [Field K] [Fintype K] (w : PowerSeries K) (m : ℕ) :
    PowerSeries.subst (PowerSeries.X ^ (Fintype.card K ^ m) : PowerSeries K) w =
      w ^ (Fintype.card K ^ m) := by
  rw [← PowerSeries.expand_apply _ (pow_ne_zero m Fintype.card_ne_zero)]
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ]
    rw [PowerSeries.expand_mul _ (pow_ne_zero m Fintype.card_ne_zero) _ Fintype.card_ne_zero,
      FiniteField.PowerSeries.expand_card, map_pow, ih, pow_mul]


/-- Package the coefficient list in one series for subsequent substitutions. -/
public noncomputable def pack (H : ℕ → MvPowerSeries (Fin d) k) :
    MvPowerSeries (Fin (d+1)) k :=
  (MvPowerSeries.finSuccEquiv k d).symm (PowerSeries.mk H)

public theorem subst_pack (H : ℕ → MvPowerSeries (Fin d) k)
    {u : PowerSeries k} {z : Fin d → PowerSeries k}
    (hu : PowerSeries.constantCoeff u = 0) (hz : ∀ i, PowerSeries.constantCoeff (z i) = 0) :
    subst (Fin.cons u z : Fin (d+1) → PowerSeries k) (pack H) = evalAt u H z := by
  rw [subst_split _ hu hz]
  simp [pack]

public theorem subst_frobenius {K : Type*} [Field K] [Fintype K]
    (f : MvPowerSeries σ K) (z : σ → PowerSeries K)
    (hz : ∀ i, PowerSeries.constantCoeff (z i) = 0) (m : ℕ) :
    subst (fun i => z i ^ (Fintype.card K ^ m)) f =
      subst z f ^ (Fintype.card K ^ m) := by
  have hs : HasSubst z := hasSubst_of_constantCoeff_zero hz
  have hQ := pow_ne_zero m (Fintype.card_ne_zero (α := K))
  have h : PowerSeries.expand (Fintype.card K ^ m) hQ (subst z f) =
      subst (fun i => PowerSeries.expand (Fintype.card K ^ m) hQ (z i)) f :=
    MvPowerSeries.expand_subst _ hQ hs (φ := f)
  simpa only [PowerSeries.expand_apply, power_subst] using h.symm

/-- Translate a system of equations by a point depending only on the
first variable. The old coefficient parameter may itself be any series
of positive order, in particular a separate variable. -/
public theorem translated {g : ℕ}
    (law : Fin g → MvPowerSeries (Fin g ⊕ Fin g) k)
    (hlaw : ∀ i, constantCoeff (law i) = 0)
    (c : Fin g → PowerSeries k) (hc : ∀ i, PowerSeries.constantCoeff (c i) = 0)
    (a : MvPowerSeries (Fin (d+1)) k) (ha : constantCoeff a = 0)
    (ι : Fin g → Fin d) (H : ℕ → MvPowerSeries (Fin g) k) :
    ∃ G : ℕ → MvPowerSeries (Fin d) k, ∀ (u : PowerSeries k) (z : Fin d → PowerSeries k),
      PowerSeries.constantCoeff u = 0 → (∀ i, PowerSeries.constantCoeff (z i) = 0) →
      evalAt u G z = evalAt (subst (Fin.cons u z : Fin (d+1) → PowerSeries k) a) H
        (fun i => subst (Sum.elim (z ∘ ι) (fun j => PowerSeries.subst u (c j))) (law i)) := by
  let b : Fin g ⊕ Fin g → MvPowerSeries (Fin (d+1)) k :=
    Sum.elim (fun i => X (ι i).succ) (fun i => (c i).toMvPowerSeries 0)
  have hb (i) : constantCoeff (b i) = 0 := by
    cases i with
    | inl i => exact constantCoeff_X _
    | inr i =>
      change constantCoeff ((c i).toMvPowerSeries (0 : Fin (d+1))) = 0
      rw [PowerSeries.toMvPowerSeries_apply, constantCoeff_rename]
      exact hc i
  have hb' := hasSubst_of_constantCoeff_zero hb
  let v : Fin g → MvPowerSeries (Fin (d+1)) k := fun i => subst b (law i)
  have hv (i) : constantCoeff (v i) = 0 :=
    constantCoeff_subst_eq_zero hb' hb (hlaw i)
  let t : Fin (g+1) → MvPowerSeries (Fin (d+1)) k := Fin.cons a v
  have ht : HasSubst t := by
    apply hasSubst_of_constantCoeff_zero
    intro i
    cases i using Fin.cases with
    | zero => simpa [t] using ha
    | succ j => simpa [t] using hv j
  let G := subst t (pack H)
  refine ⟨fun i => PowerSeries.coeff i (MvPowerSeries.finSuccEquiv k d G), ?_⟩
  intro u z hu hz
  let w : Fin (d+1) → PowerSeries k := Fin.cons u z
  have hw0 := cons_zero hu hz
  have hw : HasSubst w := hasSubst_of_constantCoeff_zero hw0
  have hwv (i) : PowerSeries.constantCoeff (subst w (v i)) = 0 :=
    constantCoeff_subst_eq_zero hw hw0 (hv i)
  have htw : (fun i => subst w (t i)) =
      (Fin.cons (subst w a) (fun i => subst w (v i)) : Fin (g+1) → PowerSeries k) := by
    funext i
    cases i using Fin.cases <;> simp [t]
  have hbw : (fun i => subst w (b i)) =
      Sum.elim (z ∘ ι) (fun j => PowerSeries.subst u (c j)) := by
    funext i
    cases i with
    | inl i => simp [b, subst_X hw, w]
    | inr i =>
      change subst w ((c i).toMvPowerSeries 0) = PowerSeries.subst u (c i)
      rw [PowerSeries.subst_toMvPowerSeries hw]
      simp [w]
  rw [← subst_split G hu hz]
  change subst w (subst t (pack H)) = _
  rw [subst_comp_subst_apply ht hw, htw,
    subst_pack H (u := subst w a) (constantCoeff_subst_eq_zero hw hw0 ha) hwv]
  simp_rw [v, subst_comp_subst_apply hb' hw, hbw]
  rfl

end OrdinaryML.Chart
