-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.FormalGroupLaw
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# The `ℤ_p`-module action and scalar continuity at integral formal points `𝒫(R)` and `𝒫(R_∞)` (§3.1)

For a `g`-dimensional commutative formal group law `Φ` over a field `k` of characteristic `p > 0`, finite for Frobenius and the direct limit,
* In `𝒫(R)`, multiplication by `n : ℕ` has linear term `n • z` modulo higher powers of `t`.
* Multiplication by `p` increases any common lower bound on the coordinate valuations by one.
* By induction, `(p ^ m) • z` vanishes in degrees `< m + 1` for every `z ∈ 𝒫(R)`.
* Therefore `a : ℤ_[p]` acts on `z ∈ 𝒫(R)` by the explicit coefficientwise formula
  `coeff d ((a • z).val i) = coeff d ((PadicInt.appr a (d + 1) • z).val i)`,
  which is independent of any truncation precision `m > d`.
* Under these hypotheses the following hold.
  - `Module ℤ_[p] (FormalPointsR Φ)`,
  - `Continuous fun a : ℤ_[p] => (a • z).val` for the `t`-adic (`PowerSeries.WithPiTopology`) topology,
  - `frobR Φ (a • z) = a • frobR Φ z`,
  - Extension to `Module ℤ_[p] (FormalPointsInf Φ)` on `𝒫(R_∞)` commuting with `frobInf`.
-/

@[expose] public section

open scoped PowerSeries.WithPiTopology

namespace OrdinaryML.Honest

section Vanish

variable {k : Type} [Field k] {g : ℕ} {Φ : FormalGroupLaw k (Fin g)}

/-- Every coordinate of `x` vanishes in degrees `< d`. -/
def VanishLt (x : FormalPointsR Φ) (d : ℕ) : Prop :=
  ∀ i : Fin g, ∀ m < d, PowerSeries.coeff m (x.val i) = 0

lemma vanishLt_one (x : FormalPointsR Φ) : VanishLt x 1 := by
  intro i m hm
  have hm0 : m = 0 := by omega
  subst hm0
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact x.zero_const i

lemma vanishLt_zero (d : ℕ) : VanishLt (0 : FormalPointsR Φ) d := fun _ _ _ => map_zero _

lemma vanishLt_mono {x : FormalPointsR Φ} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (hx : VanishLt x d₂) :
    VanishLt x d₁ := fun i m hm => hx i m (lt_of_lt_of_le hm h)

lemma vanishLt_add {x y : FormalPointsR Φ} {d : ℕ} (hx : VanishLt x d) (hy : VanishLt y d) :
    VanishLt (x + y) d := by
  intro i m hm
  rw [FormalPointsR.val_add,
    Φ.coeff_subst_F_of_vanish_lt x.zero_const y.zero_const (n := m)
      (fun s r hr => hx s r (lt_trans hr hm)) (fun s r hr => hy s r (lt_trans hr hm)) i,
    hx i m hm, hy i m hm, add_zero]

lemma coeff_add_of_vanishLt {x y : FormalPointsR Φ} {d : ℕ}
    (hx : VanishLt x d) (hy : VanishLt y d) (i : Fin g) :
    PowerSeries.coeff d ((x + y).val i) =
      PowerSeries.coeff d (x.val i) + PowerSeries.coeff d (y.val i) :=
  Φ.coeff_subst_F_of_vanish_lt x.zero_const y.zero_const hx hy i

lemma vanishLt_nsmul {x : FormalPointsR Φ} {d : ℕ} (hx : VanishLt x d) (n : ℕ) :
    VanishLt (n • x) d := by
  induction n with
  | zero => simpa using vanishLt_zero (Φ := Φ) d
  | succ n ih =>
    rw [succ_nsmul]
    exact vanishLt_add ih hx

lemma coeff_nsmul_of_vanishLt {x : FormalPointsR Φ} {d : ℕ} (hx : VanishLt x d) (n : ℕ)
    (i : Fin g) :
    PowerSeries.coeff d ((n • x).val i) = (n : k) * PowerSeries.coeff d (x.val i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, coeff_add_of_vanishLt (vanishLt_nsmul hx n) hx i, ih]
    push_cast
    ring

/-- If `x` vanishes in degrees `< d`, then `coeff m (y + x) = coeff m y` for all `m < d`. -/
lemma coeff_add_eq_of_vanishLt (y : FormalPointsR Φ) {x : FormalPointsR Φ} {d : ℕ}
    (hx : VanishLt x d) (i : Fin g) {m : ℕ} (hm : m < d) :
    PowerSeries.coeff m ((y + x).val i) = PowerSeries.coeff m (y.val i) := by
  have h1 := Φ.coeff_subst_F_congr y.zero_const x.zero_const (fun _ => map_zero _) (n := m)
    (fun s r hr => by rw [hx s r (lt_trans hr hm), map_zero]) i
  rw [hx i m hm, sub_zero, map_zero, sub_zero] at h1
  have h2 : MvPowerSeries.subst (Sum.elim y.val (fun _ => (0 : PowerSeries k))) (Φ.F i) = y.val i := by
    exact congrArg (fun z : FormalPointsR Φ => z.val i) (add_zero y)
  rw [h2] at h1
  exact h1

lemma vanishLt_neg {x : FormalPointsR Φ} {d : ℕ} (hx : VanishLt x d) : VanishLt (-x) d := by
  intro i m hm
  suffices h : ∀ r < d, ∀ s : Fin g, PowerSeries.coeff r ((-x).val s) = 0 from h m hm i
  intro r hr
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro s
    have h0 : PowerSeries.coeff r ((x + (-x)).val s) = 0 := by
      rw [add_neg_cancel]; exact map_zero _
    have h1 := Φ.coeff_subst_F_of_vanish_lt x.zero_const (-x).zero_const (n := r)
      (fun j l hl => hx j l (lt_trans hl hr))
      (fun j l hl => ih l hl (lt_trans hl hr) j) s
    rw [FormalPointsR.val_add] at h0
    rw [hx s r hr, zero_add] at h1
    exact h1.symm.trans h0

/-- In characteristic `p`, vanishing below degree `d` implies vanishing below degree `d + 1` after multiplication by `p`. -/
theorem vanishLt_p_nsmul {p : ℕ} [CharP k p] {x : FormalPointsR Φ} {d : ℕ}
    (hx : VanishLt x d) : VanishLt (p • x) (d + 1) := by
  intro i m hm
  by_cases hmd : m < d
  · exact vanishLt_nsmul hx p i m hmd
  · have hmeq : m = d := by omega
    subst hmeq
    rw [coeff_nsmul_of_vanishLt hx p i, CharP.cast_eq_zero k p, zero_mul]

/-- By induction, `(p ^ m) • x` vanishes in all degrees `< m + 1` (for any `x ∈ 𝒫(R)`). -/
theorem vanishLt_pow_p_nsmul {p : ℕ} [CharP k p] (x : FormalPointsR Φ) (m : ℕ) :
    VanishLt ((p ^ m) • x) (m + 1) := by
  induction m with
  | zero => simpa using vanishLt_one x
  | succ m ih =>
    rw [pow_succ, mul_nsmul]
    exact vanishLt_p_nsmul (p := p) ih

/-- If `n₁ ≡ n₂ [MOD p ^ d]`, then `(n₁ • x)` and `(n₂ • x)` agree on all coefficients `< d`. -/
theorem coeff_nsmul_eq_of_modEq {p : ℕ} [CharP k p] (x : FormalPointsR Φ)
    {n₁ n₂ d : ℕ} (hmod : n₁ ≡ n₂ [MOD p ^ d]) (i : Fin g) {m : ℕ} (hm : m < d) :
    PowerSeries.coeff m ((n₁ • x).val i) = PowerSeries.coeff m ((n₂ • x).val i) := by
  rcases le_total n₁ n₂ with hle | hle
  · obtain ⟨r, hr⟩ : p ^ d ∣ n₂ - n₁ := (Nat.modEq_iff_dvd' hle).mp hmod
    have heq : n₂ = n₁ + p ^ d * r := by omega
    rw [heq, add_nsmul, mul_nsmul]
    exact (coeff_add_eq_of_vanishLt (n₁ • x)
      (vanishLt_nsmul (vanishLt_mono (by omega : d ≤ d + 1) (vanishLt_pow_p_nsmul (p := p) x d)) r)
      i hm).symm
  · obtain ⟨r, hr⟩ : p ^ d ∣ n₁ - n₂ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have heq : n₁ = n₂ + p ^ d * r := by omega
    rw [heq, add_nsmul, mul_nsmul]
    exact coeff_add_eq_of_vanishLt (n₂ • x)
      (vanishLt_nsmul (vanishLt_mono (by omega : d ≤ d + 1) (vanishLt_pow_p_nsmul (p := p) x d)) r)
      i hm

end Vanish

/-! ## Explicit `ℤ_[p]`-module structure on `FormalPointsR Φ` and `FormalPointsInf Φ` -/

section PadicModule

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
variable [TopologicalSpace k] [DiscreteTopology k] {g : ℕ}
variable {Φ : FormalGroupLaw k (Fin g)}

/-- Explicit `ℤ_[p]`-scalar multiplication on `𝒫(R)`:
`coeff d ((a • x).val i) = coeff d ((PadicInt.appr a (d + 1) • x).val i)`. -/
noncomputable def smulR (a : ℤ_[p]) (x : FormalPointsR Φ) : FormalPointsR Φ where
  val i := PowerSeries.mk fun d =>
    PowerSeries.coeff d ((PadicInt.appr a (d + 1) • x).val i)
  zero_const i := by
    simp only [PowerSeries.constantCoeff_mk]
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact (PadicInt.appr a 1 • x).zero_const i

omit [CharP k p] [TopologicalSpace k] [DiscreteTopology k] in
lemma coeff_smulR (a : ℤ_[p]) (x : FormalPointsR Φ) (i : Fin g) (d : ℕ) :
    PowerSeries.coeff d ((smulR a x).val i) =
      PowerSeries.coeff d ((PadicInt.appr a (d + 1) • x).val i) := by
  simp [smulR]

/-- Helper: if `(p ^ m : ℤ_[p]) ∣ (n₁ : ℤ_[p]) - (n₂ : ℤ_[p])`, then `n₁ ≡ n₂ [MOD p ^ m]`. -/
private lemma nat_modEq_of_padicInt_dvd {m n₁ n₂ : ℕ}
    (h : ((p : ℤ_[p]) ^ m) ∣ (n₁ : ℤ_[p]) - (n₂ : ℤ_[p])) : n₁ ≡ n₂ [MOD p ^ m] := by
  have h0 : PadicInt.toZModPow m ((n₁ : ℤ_[p]) - (n₂ : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact h
  rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at h0
  exact (ZMod.natCast_eq_natCast_iff n₁ n₂ (p ^ m)).mp h0

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- `coeff d ((smulR a x).val i)` agrees with `n • x` for any `n : ℕ` with `p^(d+1) ∣ a - n` in `ℤ_[p]`. -/
lemma coeff_smulR_eq_of_dvd (a : ℤ_[p]) (x : FormalPointsR Φ) (n : ℕ) (i : Fin g) (d : ℕ)
    (h : (p : ℤ_[p]) ^ (d + 1) ∣ a - (n : ℤ_[p])) :
    PowerSeries.coeff d ((smulR a x).val i) = PowerSeries.coeff d ((n • x).val i) := by
  rw [coeff_smulR]
  apply coeff_nsmul_eq_of_modEq (p := p) x _ i (Nat.lt_succ_self d)
  have h1 : (p : ℤ_[p]) ^ (d + 1) ∣ a - (PadicInt.appr a (d + 1) : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec (d + 1) a)
  have hsub : (p : ℤ_[p]) ^ (d + 1) ∣
      (PadicInt.appr a (d + 1) : ℤ_[p]) - (n : ℤ_[p]) := by
    have := dvd_sub h h1
    simpa [sub_sub_sub_cancel_left] using this
  exact nat_modEq_of_padicInt_dvd hsub

omit [TopologicalSpace k] [DiscreteTopology k] in
lemma smulR_natCast (n : ℕ) (x : FormalPointsR Φ) : smulR (n : ℤ_[p]) x = n • x := by
  apply FormalPointsR.ext
  intro i
  apply PowerSeries.ext
  intro d
  exact coeff_smulR_eq_of_dvd (n : ℤ_[p]) x n i d (by simp)

omit [DiscreteTopology k] in
/-- `smulR` is continuous in the scalar `a : ℤ_[p]` for the `t`-adic topology! -/
theorem continuous_smulR (x : FormalPointsR Φ) :
    Continuous fun a : ℤ_[p] => (smulR a x).val := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro e
  let d : ℕ := e ()
  have he : e = Finsupp.single () d := by ext; simp [d]
  change Continuous fun a : ℤ_[p] => MvPowerSeries.coeff e ((smulR a x).val i)
  rw [he]
  change Continuous fun a : ℤ_[p] => PowerSeries.coeff d ((smulR a x).val i)
  rw [continuous_iff_continuousAt]
  intro a₀
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hδ : 0 < (p : ℝ) ^ (-(d + 1 : ℤ)) := zpow_pos hp _
  refine (continuousAt_const (y := PowerSeries.coeff d ((smulR a₀ x).val i))).congr ?_
  filter_upwards [Metric.ball_mem_nhds a₀ hδ] with a ha
  rw [Metric.mem_ball, dist_eq_norm_sub] at ha
  have hdvd : (p : ℤ_[p]) ^ (d + 1) ∣ a - a₀ := by
    simpa [Ideal.mem_span_singleton] using
      (PadicInt.norm_le_pow_iff_mem_span_pow (a - a₀) (d + 1)).mp ha.le
  have h0 : (p : ℤ_[p]) ^ (d + 1) ∣ a₀ - (PadicInt.appr a₀ (d + 1) : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec (d + 1) a₀)
  have hsum : (p : ℤ_[p]) ^ (d + 1) ∣ a - (PadicInt.appr a₀ (d + 1) : ℤ_[p]) := by
    simpa [sub_add_sub_cancel] using dvd_add hdvd h0
  change PowerSeries.coeff d ((smulR a₀ x).val i) = PowerSeries.coeff d ((smulR a x).val i)
  rw [coeff_smulR_eq_of_dvd a x (PadicInt.appr a₀ (d + 1)) i d hsum, coeff_smulR]

/-- Continuity of `FormalPointsR` addition in coordinates. -/
private lemma continuous_val_add {B : Type*} [TopologicalSpace B] {f g' : B → FormalPointsR Φ}
    (hf : Continuous fun b => (f b).val) (hg : Continuous fun b => (g' b).val) :
    Continuous fun b => (f b + g' b).val := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro e
  let d : ℕ := e ()
  have he : e = Finsupp.single () d := by ext; simp [d]
  change Continuous fun b : B => MvPowerSeries.coeff e ((f b + g' b).val i)
  rw [he]
  change Continuous fun b : B => PowerSeries.coeff d ((f b + g' b).val i)
  rw [continuous_iff_continuousAt]
  intro b₀
  have hnbhd : ∀ᶠ b in nhds b₀,
      ∀ (j : Fin g) (m : Fin (d + 1)),
        PowerSeries.coeff m.1 ((f b).val j) = PowerSeries.coeff m.1 ((f b₀).val j) ∧
        PowerSeries.coeff m.1 ((g' b).val j) = PowerSeries.coeff m.1 ((g' b₀).val j) := by
    rw [Filter.eventually_all]
    intro j
    rw [Filter.eventually_all]
    intro m
    have h1 : ∀ᶠ b in nhds b₀,
        PowerSeries.coeff m.1 ((f b).val j) = PowerSeries.coeff m.1 ((f b₀).val j) := by
      have hcont : Continuous fun b : B => PowerSeries.coeff m.1 ((f b).val j) :=
        (continuous_apply (Finsupp.single () m.1)).comp ((continuous_apply j).comp hf)
      exact hcont.continuousAt.preimage_mem_nhds
        ((isOpen_discrete {PowerSeries.coeff m.1 ((f b₀).val j)}).mem_nhds rfl)
    have h2 : ∀ᶠ b in nhds b₀,
        PowerSeries.coeff m.1 ((g' b).val j) = PowerSeries.coeff m.1 ((g' b₀).val j) := by
      have hcont : Continuous fun b : B => PowerSeries.coeff m.1 ((g' b).val j) :=
        (continuous_apply (Finsupp.single () m.1)).comp ((continuous_apply j).comp hg)
      exact hcont.continuousAt.preimage_mem_nhds
        ((isOpen_discrete {PowerSeries.coeff m.1 ((g' b₀).val j)}).mem_nhds rfl)
    exact h1.and h2
  refine (continuousAt_const (y := PowerSeries.coeff d ((f b₀ + g' b₀).val i))).congr ?_
  filter_upwards [hnbhd] with b hb
  symm
  have h1 := Φ.coeff_subst_F_congr (f b).zero_const (g' b).zero_const (g' b₀).zero_const (n := d)
    (fun j m hm => (hb j ⟨m, Nat.lt_succ_of_lt hm⟩).2) i
  have hgd : PowerSeries.coeff d ((g' b).val i) = PowerSeries.coeff d ((g' b₀).val i) :=
    (hb i ⟨d, Nat.lt_succ_self d⟩).2
  rw [hgd, sub_left_inj] at h1
  have h2 := Φ.coeff_subst_F_congr (g' b₀).zero_const (f b).zero_const (f b₀).zero_const (n := d)
    (fun j m hm => (hb j ⟨m, Nat.lt_succ_of_lt hm⟩).1) i
  have hfd : PowerSeries.coeff d ((f b).val i) = PowerSeries.coeff d ((f b₀).val i) :=
    (hb i ⟨d, Nat.lt_succ_self d⟩).1
  rw [hfd, sub_left_inj] at h2
  have hcomm1 : MvPowerSeries.subst (Sum.elim (f b).val (g' b₀).val) (Φ.F i) =
      MvPowerSeries.subst (Sum.elim (g' b₀).val (f b).val) (Φ.F i) :=
    congrArg (fun z : FormalPointsR Φ => z.val i) (add_comm (f b) (g' b₀))
  have hcomm2 : MvPowerSeries.subst (Sum.elim (f b₀).val (g' b₀).val) (Φ.F i) =
      MvPowerSeries.subst (Sum.elim (g' b₀).val (f b₀).val) (Φ.F i) :=
    congrArg (fun z : FormalPointsR Φ => z.val i) (add_comm (f b₀) (g' b₀))
  change PowerSeries.coeff d (MvPowerSeries.subst (Sum.elim (f b).val (g' b).val) (Φ.F i)) =
    PowerSeries.coeff d (MvPowerSeries.subst (Sum.elim (f b₀).val (g' b₀).val) (Φ.F i))
  rw [h1, hcomm1, h2, ← hcomm2]

/-- Every `ℤ_[p]`-module law on `FormalPointsR Φ` follows directly from `smulR` (unconditionally). -/
noncomputable instance instModulePadicIntR : Module ℤ_[p] (FormalPointsR Φ) where
  smul := smulR
  one_smul x := by
    change smulR (1 : ℤ_[p]) x = x
    simpa using smulR_natCast (p := p) 1 x
  zero_smul x := by
    change smulR (0 : ℤ_[p]) x = 0
    simpa using smulR_natCast (p := p) 0 x
  smul_zero a := by
    apply FormalPointsR.ext; intro i; apply PowerSeries.ext; intro d
    change PowerSeries.coeff d ((smulR a 0).val i) = 0
    simp [smulR]
  smul_add a x y := by
    have h1 := continuous_smulR (p := p) (x + y)
    have h2 := continuous_val_add (continuous_smulR (p := p) x) (continuous_smulR (p := p) y)
    have heq := PadicInt.denseRange_natCast.equalizer h1 h2 (by
      funext n
      simp only [Function.comp_apply, smulR_natCast, smul_add])
    exact FormalPointsR.ext (congrFun (congrFun heq a))
  add_smul a b x := by
    have hnat : ∀ (a : ℤ_[p]) (n : ℕ), smulR (a + (n : ℤ_[p])) x = smulR a x + n • x := by
      intro a n
      have h1 : Continuous fun t : ℤ_[p] => (smulR (t + (n : ℤ_[p])) x).val :=
        (continuous_smulR (p := p) x).comp (continuous_id.add continuous_const)
      have h2 : Continuous fun t : ℤ_[p] => (smulR t x + n • x).val :=
        continuous_val_add (f := fun t => smulR t x) (g' := fun _ => n • x)
          (continuous_smulR (p := p) x) continuous_const
      have heq := PadicInt.denseRange_natCast.equalizer h1 h2 (by
        funext m
        simp only [Function.comp_apply, ← Nat.cast_add, smulR_natCast, add_nsmul])
      exact FormalPointsR.ext (congrFun (congrFun heq a))
    have h1 : Continuous fun t : ℤ_[p] => (smulR (a + t) x).val :=
      (continuous_smulR (p := p) x).comp (continuous_const.add continuous_id)
    have h2 : Continuous fun t : ℤ_[p] => (smulR a x + smulR t x).val :=
      continuous_val_add (f := fun _ => smulR a x) (g' := fun t => smulR t x)
        continuous_const (continuous_smulR (p := p) x)
    have heq := PadicInt.denseRange_natCast.equalizer h1 h2 (by
      funext n
      simp only [Function.comp_apply, smulR_natCast]
      exact congrArg FormalPointsR.val (hnat a n))
    exact FormalPointsR.ext (congrFun (congrFun heq b))
  mul_smul a b x := by
    apply FormalPointsR.ext
    intro i
    apply PowerSeries.ext
    intro d
    let m := PadicInt.appr a (d + 1)
    let n := PadicInt.appr b (d + 1)
    have ha : (p : ℤ_[p]) ^ (d + 1) ∣ a - (m : ℤ_[p]) :=
      Ideal.mem_span_singleton.mp (PadicInt.appr_spec (d + 1) a)
    have hb : (p : ℤ_[p]) ^ (d + 1) ∣ b - (n : ℤ_[p]) :=
      Ideal.mem_span_singleton.mp (PadicInt.appr_spec (d + 1) b)
    have hab : (p : ℤ_[p]) ^ (d + 1) ∣ a * b - ((m * n : ℕ) : ℤ_[p]) := by
      have hdecomp : a * b - ((m * n : ℕ) : ℤ_[p]) =
          (a - (m : ℤ_[p])) * b + (m : ℤ_[p]) * (b - (n : ℤ_[p])) := by push_cast; ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb _)
    change PowerSeries.coeff d ((smulR (a * b) x).val i) =
      PowerSeries.coeff d ((smulR a (smulR b x)).val i)
    rw [coeff_smulR_eq_of_dvd (a * b) x (m * n) i d hab, coeff_smulR]
    have hagree : ∀ (r : ℕ) (y z : FormalPointsR Φ),
        (∀ j, ∀ t < d + 1, PowerSeries.coeff t (y.val j) = PowerSeries.coeff t (z.val j)) →
        ∀ j, ∀ t < d + 1, PowerSeries.coeff t ((r • y).val j) = PowerSeries.coeff t ((r • z).val j) := by
      intro r y z hyz
      induction r with
      | zero => intro j t _; simp
      | succ r ih =>
        intro j t ht
        rw [succ_nsmul, succ_nsmul]
        have h1 := Φ.coeff_subst_F_congr (r • y).zero_const y.zero_const z.zero_const (n := t)
          (fun s l hl => hyz s l (lt_trans hl ht)) j
        rw [hyz j t ht, sub_left_inj] at h1
        have h2 := Φ.coeff_subst_F_congr z.zero_const (r • y).zero_const (r • z).zero_const (n := t)
          (fun s l hl => ih s l (lt_trans hl ht)) j
        rw [ih j t ht, sub_left_inj] at h2
        have hc1 : MvPowerSeries.subst (Sum.elim (r • y).val z.val) (Φ.F j) =
            MvPowerSeries.subst (Sum.elim z.val (r • y).val) (Φ.F j) :=
          congrArg (fun u : FormalPointsR Φ => u.val j) (add_comm (r • y) z)
        have hc2 : MvPowerSeries.subst (Sum.elim (r • z).val z.val) (Φ.F j) =
            MvPowerSeries.subst (Sum.elim z.val (r • z).val) (Φ.F j) :=
          congrArg (fun u : FormalPointsR Φ => u.val j) (add_comm (r • z) z)
        change PowerSeries.coeff t (MvPowerSeries.subst (Sum.elim (r • y).val y.val) (Φ.F j)) =
          PowerSeries.coeff t (MvPowerSeries.subst (Sum.elim (r • z).val z.val) (Φ.F j))
        rw [h1, hc1, h2, ← hc2]
    have hbx : ∀ j, ∀ t < d + 1,
        PowerSeries.coeff t ((smulR b x).val j) = PowerSeries.coeff t ((n • x).val j) := by
      intro j t ht
      exact coeff_smulR_eq_of_dvd b x n j t
        (dvd_trans (pow_dvd_pow (p : ℤ_[p]) ht) hb)
    rw [mul_comm m n, mul_nsmul]
    exact (hagree m (smulR b x) (n • x) hbx i d (Nat.lt_succ_self d)).symm

/-- `frobR` is `ℤ_[p]`-linear (commutes with `smulR`). -/
theorem frobR_smul [Fintype k] (a : ℤ_[p]) (x : FormalPointsR Φ) :
    FormalPointsR.frobR Φ (a • x) = a • FormalPointsR.frobR Φ x := by
  have h1 : Continuous fun t : ℤ_[p] => (FormalPointsR.frobR Φ (t • x)).val := by
    apply continuous_pi
    intro i
    change Continuous fun t : ℤ_[p] => ((smulR t x).val i) ^ Fintype.card k
    exact ((continuous_apply i).comp (continuous_smulR (p := p) x)).pow (Fintype.card k)
  have h2 : Continuous fun t : ℤ_[p] => (t • FormalPointsR.frobR Φ x).val :=
    continuous_smulR (p := p) (FormalPointsR.frobR Φ x)
  have heq := PadicInt.denseRange_natCast.equalizer h1 h2 (by
    funext n
    simp only [Function.comp_apply]
    change (FormalPointsR.frobR Φ (smulR (n : ℤ_[p]) x)).val =
      (smulR (n : ℤ_[p]) (FormalPointsR.frobR Φ x)).val
    rw [smulR_natCast, smulR_natCast, map_nsmul])
  exact FormalPointsR.ext (congrFun (congrFun heq a))

private lemma frobR_iter_smul [Fintype k] (n : ℕ) (a : ℤ_[p]) (x : FormalPointsR Φ) :
    (⇑(FormalPointsR.frobR Φ))^[n] (a • x) = a • (⇑(FormalPointsR.frobR Φ))^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, frobR_smul, Function.iterate_succ_apply']

omit [TopologicalSpace k] [DiscreteTopology k] in
private lemma frobR_iter_add' [Fintype k] (n : ℕ) (x y : FormalPointsR Φ) :
    (⇑(FormalPointsR.frobR Φ))^[n] (x + y) =
      (⇑(FormalPointsR.frobR Φ))^[n] x + (⇑(FormalPointsR.frobR Φ))^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- Extension of the `ℤ_[p]`-module structure to `𝒫(R_∞) = FormalPointsInf Φ`. -/
noncomputable instance instModulePadicIntInf [Fintype k] : Module ℤ_[p] (FormalPointsInf Φ) where
  smul a := Quotient.lift (fun p' => FormalPointsInf.mk p'.1 (a • p'.2)) (by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    change (⇑(FormalPointsR.frobR Φ))^[m] x = (⇑(FormalPointsR.frobR Φ))^[n] y at h
    rw [FormalPointsInf.mk_eq_iff, frobR_iter_smul, frobR_iter_smul, h])
  one_smul x := by
    induction x using Quotient.ind with | _ a =>
    change FormalPointsInf.mk a.1 ((1 : ℤ_[p]) • a.2) = FormalPointsInf.mk a.1 a.2
    rw [one_smul]
  mul_smul r s x := by
    induction x using Quotient.ind with | _ a =>
    change FormalPointsInf.mk a.1 ((r * s) • a.2) = FormalPointsInf.mk a.1 (r • (s • a.2))
    rw [mul_smul]
  smul_zero r := by
    change FormalPointsInf.mk 0 (r • (0 : FormalPointsR Φ)) = FormalPointsInf.mk 0 0
    rw [smul_zero]
  smul_add r x y := by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    change FormalPointsInf.mk (a.1 + b.1) (r • _) = FormalPointsInf.mk (a.1 + b.1) _
    rw [smul_add, frobR_iter_smul, frobR_iter_smul]
  add_smul r s x := by
    induction x using Quotient.ind with | _ a =>
    rcases a with ⟨n, x⟩
    change FormalPointsInf.mk n ((r + s) • x) =
      FormalPointsInf.mk (n + n) ((⇑(FormalPointsR.frobR Φ))^[n] (r • x) +
        (⇑(FormalPointsR.frobR Φ))^[n] (s • x))
    rw [FormalPointsInf.mk_eq_iff, frobR_iter_add', add_smul, frobR_iter_add',
      Function.iterate_add_apply, Function.iterate_add_apply]
  zero_smul x := by
    induction x using Quotient.ind with | _ a =>
    change FormalPointsInf.mk a.1 ((0 : ℤ_[p]) • a.2) = FormalPointsInf.mk 0 0
    rw [zero_smul, FormalPointsInf.mk_eq_iff]
    have h0 : ∀ m, (⇑(FormalPointsR.frobR Φ))^[m] (0 : FormalPointsR Φ) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [Function.iterate_zero_apply, h0]

/-- `ofR : 𝒫(R) → 𝒫(R_∞)` is `ℤ_[p]`-linear. -/
lemma ofR_smul [Fintype k] (a : ℤ_[p]) (x : FormalPointsR Φ) :
    FormalPointsInf.ofR (a • x) = a • FormalPointsInf.ofR x := rfl

/-- `𝒫(R)` as a `ℤ_[p]`-submodule of `𝒫(R_∞)`. -/
noncomputable def FormalPointsInf.PR [Fintype k] (Φ : FormalGroupLaw k (Fin g)) :
    Submodule ℤ_[p] (FormalPointsInf Φ) where
  carrier := (FormalPointsInf.ofR (Φ := Φ)).range
  add_mem' := (FormalPointsInf.ofR (Φ := Φ)).range.add_mem'
  zero_mem' := (FormalPointsInf.ofR (Φ := Φ)).range.zero_mem'
  smul_mem' a _ hx := by
    obtain ⟨z, rfl⟩ := hx
    exact ⟨a • z, rfl⟩

theorem continuous_coord_smul_inf [Fintype k] (x : FormalPointsInf Φ)
    (hx : x ∈ FormalPointsInf.PR Φ) :
    Continuous fun a : ℤ_[p] => FormalPointsInf.coord (a • x) := by
  obtain ⟨z, rfl⟩ := hx
  have hfun : (fun a : ℤ_[p] => FormalPointsInf.coord (a • FormalPointsInf.ofR z)) =
      fun a : ℤ_[p] => (smulR a z).val := by
    funext a
    rw [← ofR_smul, FormalPointsInf.coord_ofR]
    rfl
  rw [hfun]
  exact continuous_smulR (p := p) z

end PadicModule

end OrdinaryML.Honest
