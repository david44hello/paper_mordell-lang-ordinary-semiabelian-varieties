-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.FormalGroupLaw
public import OrdinaryML.Honest.PadicAction
public import OrdinaryML.Honest.Schemes
public import OrdinaryML.Defs
public import OrdinaryML.Proofs.ChartSeries
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Honest Local Scheme Bridge & Scheme-Level Theorem B (§3–§4)

Given a finite field `k = 𝔽_q` of characteristic `p`, `R = k[[t]]`, `K = k((t))`,
`K̄ = AlgebraicClosure K`, a `g`-dimensional commutative formal group law `Φ` over `k`,
a semiabelian variety `G_Kbar` over `K̄`, and a `ConstantFormalChart` (a finite-type
`R`-algebra `A`, a formal evaluation map `θ : A →ₐ[R] MvPowerSeries (Fin g) R`, and an
injective formal-point group embedding `emb : 𝒫(R_∞) ↪ G_Kbar(K̄)` satisfying the standard
affine-chart restriction property `closed_cut_out` for Zariski-closed subsets):

We prove directly from those chart data (strictly Lean's 3 standard axioms):
1. The `q`-Frobenius automorphism `frobQ : K̄ ≃+* K̄` and level embeddings `ιR n : k[[t]] →+* K̄`,
   `ιK n : k((t)) →+* K̄` whose union is the perfect subfield `K_∞ = ⋃_a k((t^{1/q^a})) ⊆ K̄`.
2. The ring homomorphism `packRingHom : MvPowerSeries (Fin g) (PowerSeries k) →+* MvPowerSeries (Fin (g + 1)) k`
   converting formal coordinate series into `k[[t, Z]]`.
3. The concrete `K̄`-algebra evaluation hom `evalFormal θ x : K̄ ⊗_R A →ₐ[K̄] K̄` for every
   formal point `x ∈ 𝒫(R_∞)`.
4. **Linear-system descent (§3, Equations)**: using a `K_∞`-basis of `K̄` and Noetherianity of
   `K_∞ ⊗_R A`, `formal_equations_of_closed` proves that any closed subvariety `X ⊆ G_Kbar(K̄)`
   has its trace on `𝒫(R_∞)` cut out by finitely many integral series
   `H : Fin l → ℕ → MvPowerSeries (Fin g) k` at one common finite level `a` (upgraded to every
   admissible level `n ≥ a` by `LocalModel.equations_of_levelClosed`).
5. Construction of a concrete `LocalModel p k (SemiabelianVariety.RationalPoints G_Kbar)`
   discharging EVERY field of `FormalData` and `LocalModel` (where `ClosedInf` and `LevelClosed`
   capture formal trace representability, bypassing scheme-level Galois descent of `X` itself).
6. **`theorem_B_honest`**: Theorem B on real schemes, real multidimensional formal group laws,
   and `ConstantFormalChart` (compactness of `coord '' M` is proved automatically from `M.FG`
   and our proved `continuous_coord_smul_inf`, so it is not even needed as a hypothesis).
-/

@[expose] public section

open scoped PowerSeries.WithPiTopology TensorProduct

namespace OrdinaryML.Honest

/-! ## Level embeddings `R_a ↪ K_a ↪ K_∞ ⊆ K̄` -/

section LocalField

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k] [CharP k p]

/-- `K̄ = AlgebraicClosure (k((t)))`. -/
abbrev LocalKbar : Type := AlgebraicClosure (LaurentSeries k)

instance instCharPLaurentSeries : CharP (LaurentSeries k) p :=
  charP_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective p

instance instCharPLocalKbar : CharP (LocalKbar k) p :=
  charP_of_injective_algebraMap (algebraMap (LaurentSeries k) (LocalKbar k)).injective p

instance instPerfectRingLocalKbar : PerfectRing (LocalKbar k) p :=
  PerfectField.toPerfectRing p

/-- `ZMod p`-algebra structure on `k` (via `ZMod.castHom`). -/
@[instance_reducible] noncomputable def zmodAlg : Algebra (ZMod p) k :=
  RingHom.toAlgebra (ZMod.castHom dvd_rfl k)

/-- Exponent `d` with `Fintype.card k = p ^ d`: literally `Module.finrank (ZMod p) k`. -/
noncomputable def cardExp : ℕ :=
  letI := zmodAlg p k
  Module.finrank (ZMod p) k

lemma card_eq_pow_cardExp : Fintype.card k = p ^ cardExp p k := by
  let _ := zmodAlg p k
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := k)
  rw [ZMod.card] at h
  exact h

/-- The `q`-Frobenius automorphism `x ↦ x ^ q` on `K̄ = AlgebraicClosure (k((t)))`. -/
noncomputable def frobQ : LocalKbar k ≃+* LocalKbar k :=
  (frobeniusEquiv (LocalKbar k) p) ^ cardExp p k

lemma frobQ_apply (x : LocalKbar k) : frobQ p k x = x ^ Fintype.card k := by
  unfold frobQ
  rw [← iterateFrobeniusEquiv_eq_pow, card_eq_pow_cardExp p k]
  rfl

lemma frobQ_symm_pow (x : LocalKbar k) : (frobQ p k).symm (x ^ Fintype.card k) = x := by
  rw [← frobQ_apply p k]
  exact (frobQ p k).symm_apply_apply x

lemma pow_frobQ_symm (x : LocalKbar k) : ((frobQ p k).symm x) ^ Fintype.card k = x := by
  rw [← frobQ_apply p k]
  exact (frobQ p k).apply_symm_apply x

/-- Level-`n` embedding `k((t)) ↪ K̄`, sending `t ↦ t^{1/q^n}` and fixing `k`. -/
noncomputable def ιK (n : ℕ) : LaurentSeries k →+* LocalKbar k :=
  ((frobQ p k).symm ^ n : LocalKbar k ≃+* LocalKbar k).toRingHom.comp
    (algebraMap (LaurentSeries k) (LocalKbar k))

/-- Level-`n` embedding `k[[t]] ↪ K̄`, sending `t ↦ t^{1/q^n}` and fixing `k`. -/
noncomputable def ιR (n : ℕ) : PowerSeries k →+* LocalKbar k :=
  (ιK p k n).comp (algebraMap (PowerSeries k) (LaurentSeries k))

omit [Fintype k] in
lemma ιK_injective (n : ℕ) : Function.Injective (ιK p k n) :=
  ((frobQ p k).symm ^ n).injective.comp (algebraMap (LaurentSeries k) (LocalKbar k)).injective

omit [Fintype k] in
lemma ιR_injective (n : ℕ) : Function.Injective (ιR p k n) :=
  (ιK_injective p k n).comp (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))

lemma ιK_succ_pow (n : ℕ) (f : LaurentSeries k) :
    ιK p k (n + 1) (f ^ Fintype.card k) = ιK p k n f := by
  unfold ιK
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_pow]
  rw [pow_succ']
  change ((frobQ p k).symm (((frobQ p k).symm ^ n) (algebraMap (LaurentSeries k) (LocalKbar k) f))) ^
      Fintype.card k =
    ((frobQ p k).symm ^ n) (algebraMap (LaurentSeries k) (LocalKbar k) f)
  exact pow_frobQ_symm p k _

lemma ιR_succ_pow (n : ℕ) (f : PowerSeries k) :
    ιR p k (n + 1) (f ^ Fintype.card k) = ιR p k n f := by
  unfold ιR
  rw [RingHom.comp_apply, map_pow, ιK_succ_pow]
  rfl

lemma ιR_succ_expand (n : ℕ) (f : PowerSeries k) :
    ιR p k (n + 1) (PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero f) = ιR p k n f := by
  rw [FiniteField.PowerSeries.expand_card]
  exact ιR_succ_pow p k n f

omit [Fintype k] in
lemma ιR_zero (f : PowerSeries k) :
    ιR p k 0 f = algebraMap (PowerSeries k) (LocalKbar k) f := by
  unfold ιR ιK
  simp [IsScalarTower.algebraMap_apply (PowerSeries k) (LaurentSeries k) (LocalKbar k)]

lemma ιR_pow_q_pow (n : ℕ) (f : PowerSeries k) :
    ιR p k n (f ^ (Fintype.card k ^ n)) = algebraMap (PowerSeries k) (LocalKbar k) f := by
  induction n with
  | zero => simpa using ιR_zero p k f
  | succ n ih =>
    rw [pow_succ, pow_mul, ιR_succ_pow, ih]

lemma ιR_add_pow_q_pow (a d : ℕ) (f : PowerSeries k) :
    ιR p k (a + d) (f ^ (Fintype.card k ^ d)) = ιR p k a f := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, pow_succ, pow_mul, ιR_succ_pow, ih]

lemma range_ιK_mono {n m : ℕ} (h : n ≤ m) :
    Set.range (ιK p k n) ⊆ Set.range (ιK p k m) := by
  induction m, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ m _ ih =>
    intro z hz
    obtain ⟨f, rfl⟩ := ih hz
    exact ⟨f ^ Fintype.card k, ιK_succ_pow p k m f⟩

/-- The perfect subfield `K_∞ = ⋃_{a ≥ 0} k((t^{1/q^a})) ⊆ K̄`. -/
noncomputable def KInf : Subfield (LocalKbar k) where
  carrier := { z | ∃ n : ℕ, z ∈ Set.range (ιK p k n) }
  zero_mem' := ⟨0, 0, map_zero _⟩
  one_mem' := ⟨0, 1, map_one _⟩
  add_mem' := by
    rintro x y ⟨n, f, rfl⟩ ⟨m, g, rfl⟩
    obtain ⟨f', hf'⟩ := range_ιK_mono p k (le_max_left n m) ⟨f, rfl⟩
    obtain ⟨g', hg'⟩ := range_ιK_mono p k (le_max_right n m) ⟨g, rfl⟩
    exact ⟨max n m, f' + g', by rw [map_add, hf', hg']⟩
  neg_mem' := by
    rintro x ⟨n, f, rfl⟩
    exact ⟨n, -f, map_neg _ _⟩
  mul_mem' := by
    rintro x y ⟨n, f, rfl⟩ ⟨m, g, rfl⟩
    obtain ⟨f', hf'⟩ := range_ιK_mono p k (le_max_left n m) ⟨f, rfl⟩
    obtain ⟨g', hg'⟩ := range_ιK_mono p k (le_max_right n m) ⟨g, rfl⟩
    exact ⟨max n m, f' * g', by rw [map_mul, hf', hg']⟩
  inv_mem' := by
    rintro x ⟨n, f, rfl⟩
    exact ⟨n, f⁻¹, map_inv₀ _ _⟩

lemma ιR_mem_KInf (n : ℕ) (f : PowerSeries k) : ιR p k n f ∈ KInf p k :=
  ⟨n, algebraMap (PowerSeries k) (LaurentSeries k) f, rfl⟩

/-- `PowerSeries k` embeds into `KInf p k` via `ιR p k 0`. -/
noncomputable instance instAlgebraPowerSeriesKInf : Algebra (PowerSeries k) (KInf p k) :=
  RingHom.toAlgebra ((ιR p k 0).codRestrict (KInf p k).toSubring (ιR_mem_KInf p k 0))

lemma algebraMap_KInf_val (s : PowerSeries k) :
    ((algebraMap (PowerSeries k) (KInf p k) s : KInf p k) : LocalKbar k) =
      algebraMap (PowerSeries k) (LocalKbar k) s :=
  ιR_zero p k s

omit [Fintype k] in
/-- Every element of `K_a = range (ιK a)` can be cleared of denominators by multiplying by a
power of `t^{1/q^a} = ιR a X`. -/
lemma exists_clear_denom (a : ℕ) (f : LaurentSeries k) :
    ∃ (N : ℕ) (s : PowerSeries k),
      ιR p k a (PowerSeries.X ^ N) * ιK p k a f = ιR p k a s := by
  by_cases hf : f = 0
  · subst hf; exact ⟨0, 0, by simp⟩
  · obtain ⟨⟨r, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries k)) f
    have hd0 : (d : PowerSeries k) ≠ 0 := nonZeroDivisors.ne_zero d.2
    let m : ℕ := (d : PowerSeries k).order.toNat
    have hm : (d : PowerSeries k).order = m :=
      (ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr hd0)).symm
    have hdvd : (PowerSeries.X ^ m : PowerSeries k) ∣ (d : PowerSeries k) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro n hn
      exact PowerSeries.coeff_of_lt_order n (by rw [hm]; exact_mod_cast hn)
    obtain ⟨u, hu⟩ := hdvd
    have hu_unit : IsUnit u := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h0
      have huX : (PowerSeries.X : PowerSeries k) ∣ u := by
        rw [← pow_one (PowerSeries.X : PowerSeries k), PowerSeries.X_pow_dvd_iff]
        intro n hn
        have hn0 : n = 0 := by omega
        subst hn0
        rwa [PowerSeries.coeff_zero_eq_constantCoeff]
      obtain ⟨v, rfl⟩ := huX
      have hdvd' : (PowerSeries.X ^ (m + 1) : PowerSeries k) ∣ (d : PowerSeries k) := by
        refine ⟨v, ?_⟩
        rw [hu, pow_succ, mul_assoc]
      have hcm : PowerSeries.coeff m (d : PowerSeries k) = 0 :=
        PowerSeries.X_pow_dvd_iff.mp hdvd' m (Nat.lt_succ_self m)
      have hne : PowerSeries.coeff m (d : PowerSeries k) ≠ 0 := by
        have := PowerSeries.coeff_order (φ := (d : PowerSeries k)) hd0
        simpa [m] using this
      exact hne hcm
    obtain ⟨u_inv, hu_inv⟩ := hu_unit.exists_left_inv
    refine ⟨m, u_inv * r, ?_⟩
    have hmul : algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.X ^ m) * f =
        algebraMap (PowerSeries k) (LaurentSeries k) (u_inv * r) := by
      have h1 : algebraMap (PowerSeries k) (LaurentSeries k) (u * PowerSeries.X ^ m) * f =
          algebraMap (PowerSeries k) (LaurentSeries k) r := by
        rw [mul_comm u, ← hu, mul_comm]
        exact hd
      have h2 := congrArg (algebraMap (PowerSeries k) (LaurentSeries k) u_inv * ·) h1
      simp only [map_mul, ← mul_assoc] at h2
      rw [← map_mul, hu_inv, map_one, one_mul, ← map_mul] at h2
      exact h2
    unfold ιR
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, hmul]

end LocalField

/-! ## Ring isomorphism `MvPowerSeries (Fin g) (PowerSeries k) →+* MvPowerSeries (Fin (g + 1)) k` -/

section PackSeries

variable {k : Type} [CommRing k] {g : ℕ}

/-- The `i`-th `t`-coefficient of `f ∈ (k[[t]])[[Z_1, ..., Z_g]]`, as a series in `k[[Z_1, ..., Z_g]]`. -/
noncomputable def mvCoeff (f : MvPowerSeries (Fin g) (PowerSeries k)) (i : ℕ) :
    MvPowerSeries (Fin g) k :=
  fun α => PowerSeries.coeff i (MvPowerSeries.coeff α f)

@[simp] lemma coeff_mvCoeff (f : MvPowerSeries (Fin g) (PowerSeries k)) (i : ℕ)
    (α : Fin g →₀ ℕ) :
    MvPowerSeries.coeff α (mvCoeff f i) = PowerSeries.coeff i (MvPowerSeries.coeff α f) := rfl

/-- Convert `f ∈ (k[[t]])[[Z_1, ..., Z_g]]` into `k[[Z_1, ..., Z_g]][[t]]`. -/
noncomputable def mvToPs :
    MvPowerSeries (Fin g) (PowerSeries k) →+* PowerSeries (MvPowerSeries (Fin g) k) where
  toFun f := PowerSeries.mk (mvCoeff f)
  map_zero' := by
    apply PowerSeries.ext; intro i; ext α
    rw [PowerSeries.coeff_mk, coeff_mvCoeff, map_zero, map_zero, map_zero, map_zero]
  map_one' := by
    apply PowerSeries.ext; intro i; ext α
    rw [PowerSeries.coeff_mk, coeff_mvCoeff, PowerSeries.coeff_one, MvPowerSeries.coeff_one]
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), MvPowerSeries.coeff_one]
      split_ifs <;> simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hi), map_zero]
      split_ifs <;> simp [PowerSeries.coeff_one, hi]
  map_add' f₁ f₂ := by
    apply PowerSeries.ext; intro i; ext α
    rw [map_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      coeff_mvCoeff, coeff_mvCoeff, coeff_mvCoeff, map_add, map_add]
  map_mul' f₁ f₂ := by
    apply PowerSeries.ext; intro i; ext α
    rw [PowerSeries.coeff_mk, coeff_mvCoeff, PowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
      map_sum, map_sum]
    have h1 : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal α,
        PowerSeries.coeff i (MvPowerSeries.coeff q.1 f₁ * MvPowerSeries.coeff q.2 f₂) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
          PowerSeries.coeff p.1 (MvPowerSeries.coeff q.1 f₁) *
            PowerSeries.coeff p.2 (MvPowerSeries.coeff q.2 f₂) := fun q _ =>
      PowerSeries.coeff_mul i _ _
    have h2 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        MvPowerSeries.coeff α
          (PowerSeries.coeff p.1 (PowerSeries.mk (mvCoeff f₁)) *
           PowerSeries.coeff p.2 (PowerSeries.mk (mvCoeff f₂))) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal α,
          PowerSeries.coeff p.1 (MvPowerSeries.coeff q.1 f₁) *
            PowerSeries.coeff p.2 (MvPowerSeries.coeff q.2 f₂) := fun p _ => by
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, MvPowerSeries.coeff_mul]
      rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- Ring homomorphism `k[[t]][[Z_1, ..., Z_g]] →+* k[[t, Z_1, ..., Z_g]]`. -/
noncomputable def packRingHom :
    MvPowerSeries (Fin g) (PowerSeries k) →+* MvPowerSeries (Fin (g + 1)) k :=
  ((MvPowerSeries.finSuccEquiv k g).symm.toRingHom).comp (mvToPs (k := k) (g := g))

/-- Splitting `f ∈ k[[t]][[Z]]` into its `t`-coefficient series `H_i(Z) ∈ k[[Z]]`. -/
noncomputable def splitSeries (f : MvPowerSeries (Fin g) (PowerSeries k)) :
    ℕ → MvPowerSeries (Fin g) k :=
  fun i => PowerSeries.coeff i (mvToPs f)

lemma subst_packRingHom (f : MvPowerSeries (Fin g) (PowerSeries k))
    {u : PowerSeries k} {z : Fin g → PowerSeries k}
    (hu : PowerSeries.constantCoeff u = 0) (hz : ∀ i, PowerSeries.constantCoeff (z i) = 0) :
    MvPowerSeries.subst (Fin.cons u z : Fin (g + 1) → PowerSeries k) (packRingHom f) =
      evalAt u (splitSeries f) z := by
  rw [Chart.subst_split (packRingHom f) hu hz]
  congr 1
  funext i
  simp [packRingHom, splitSeries]

lemma splitSeries_C (s : PowerSeries k) (i : ℕ) :
    splitSeries (g := g) (MvPowerSeries.C s) i = MvPowerSeries.C (PowerSeries.coeff i s) := by
  ext α
  change MvPowerSeries.coeff α (PowerSeries.coeff i (PowerSeries.mk (mvCoeff (MvPowerSeries.C s)))) =
    MvPowerSeries.coeff α (MvPowerSeries.C (PowerSeries.coeff i s))
  rw [PowerSeries.coeff_mk, coeff_mvCoeff, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
  split_ifs <;> simp

lemma subst_packRingHom_C (s : PowerSeries k) {m : ℕ} (hm : m ≠ 0)
    {z : Fin g → PowerSeries k} (hz : ∀ i, PowerSeries.constantCoeff (z i) = 0) :
    MvPowerSeries.subst (Fin.cons (PowerSeries.X ^ m) z : Fin (g + 1) → PowerSeries k)
      (packRingHom (MvPowerSeries.C s)) = PowerSeries.expand m hm s := by
  have hu : PowerSeries.constantCoeff (PowerSeries.X ^ m : PowerSeries k) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hm]
  rw [subst_packRingHom _ hu hz]
  apply PowerSeries.ext
  intro d
  simp only [evalAt, PowerSeries.coeff_mk, splitSeries_C]
  have hsub : ∀ i : ℕ, MvPowerSeries.subst z (MvPowerSeries.C (PowerSeries.coeff i s)) =
      PowerSeries.C (PowerSeries.coeff i s) := fun i => by
    have hs := FormalGroupLaw.hasSubst_ps hz
    rw [← MvPowerSeries.substAlgHom_apply hs]
    exact AlgHom.commutes (MvPowerSeries.substAlgHom hs) (PowerSeries.coeff i s)
  simp_rw [hsub]
  have hcoeff : ∀ i : ℕ, PowerSeries.coeff d
      ((PowerSeries.X ^ m) ^ i * PowerSeries.C (PowerSeries.coeff i s)) =
      if m * i = d then PowerSeries.coeff i s else 0 := fun i => by
    rw [← pow_mul, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : m * i = d
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h.symm hn),
        ite_eq_left_iff.mpr (fun hn => absurd h hn), mul_one]
    · rw [ite_eq_right_iff.mpr (fun he => absurd he.symm h),
        ite_eq_right_iff.mpr (fun he => absurd he h), mul_zero]
  simp_rw [hcoeff]
  by_cases hdvd : m ∣ d
  · obtain ⟨r, rfl⟩ := hdvd
    rw [PowerSeries.coeff_expand_mul]
    have hrm : r < m * r + 1 := by
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      nlinarith
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hir
      have hne : m * i ≠ m * r := fun he => hir (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) he)
      simp [hne]
    · intro hr; exact absurd (Finset.mem_range.mpr hrm) hr
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hdvd]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : m * i ≠ d := fun h => hdvd ⟨i, h.symm⟩
    simp [hne]

/-- Over `k = 𝔽_q`, substituting `w ^ q` into `f ∈ k[[Z]]` equals `(subst w f) ^ q`. -/
lemma subst_pow_card {k' : Type} [Field k'] [Fintype k'] {σ : Type*} [Finite σ]
    (f : MvPowerSeries σ k') {w : σ → PowerSeries k'}
    (hw : ∀ s, PowerSeries.constantCoeff (w s) = 0) :
    MvPowerSeries.subst (fun s => w s ^ Fintype.card k') f =
      (MvPowerSeries.subst w f) ^ Fintype.card k' := by
  have hw_s := FormalGroupLaw.hasSubst_ps hw
  have hwq : MvPowerSeries.HasSubst (fun s => w s ^ Fintype.card k') :=
    FormalGroupLaw.hasSubst_ps fun s => by rw [map_pow, hw s, zero_pow Fintype.card_ne_zero]
  have hexp : ∀ s : PowerSeries k', s ^ Fintype.card k' =
      PowerSeries.expand (Fintype.card k') Fintype.card_ne_zero s :=
    fun s => (FiniteField.PowerSeries.expand_card s).symm
  rw [hexp]
  apply PowerSeries.ext
  intro n
  have hlhs : PowerSeries.coeff n (MvPowerSeries.subst (fun s => w s ^ Fintype.card k') f) =
      ∑ᶠ e : σ →₀ ℕ, MvPowerSeries.coeff e f *
        PowerSeries.coeff n (e.prod fun s m => (w s ^ Fintype.card k') ^ m) := by
    simpa [PowerSeries.coeff, smul_eq_mul] using
      MvPowerSeries.coeff_subst hwq f (Finsupp.single () n)
  rw [hlhs]
  have hprod_eq : ∀ e : σ →₀ ℕ,
      (e.prod fun s m => (w s ^ Fintype.card k') ^ m) =
      PowerSeries.expand (Fintype.card k') Fintype.card_ne_zero (e.prod fun s m => w s ^ m) := by
    intro e
    rw [map_finsuppProd]
    refine Finsupp.prod_congr fun s _ => ?_
    rw [← hexp, ← pow_mul, mul_comm, pow_mul]
  simp_rw [hprod_eq]
  by_cases hdvd : Fintype.card k' ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    rw [PowerSeries.coeff_expand_mul]
    have hsubm : PowerSeries.coeff m (MvPowerSeries.subst w f) =
        ∑ᶠ e : σ →₀ ℕ, MvPowerSeries.coeff e f *
          PowerSeries.coeff m (e.prod fun s r => w s ^ r) := by
      simpa [PowerSeries.coeff, smul_eq_mul] using
        MvPowerSeries.coeff_subst hw_s f (Finsupp.single () m)
    rw [hsubm]
    exact finsum_congr fun e => by rw [PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hdvd]
    exact finsum_eq_zero_of_forall_eq_zero fun e => by
      rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hdvd, mul_zero]

/-- Re-indexing `t ↦ u^m` inside `k[[t, Z]]`. -/
noncomputable def expandT {m : ℕ} (hm : m ≠ 0) :
    MvPowerSeries (Fin (g + 1)) k →+* MvPowerSeries (Fin (g + 1)) k :=
  let a : Fin (g + 1) → MvPowerSeries (Fin (g + 1)) k :=
    Fin.cons (MvPowerSeries.X 0 ^ m) (fun i : Fin g => MvPowerSeries.X i.succ)
  have ha : MvPowerSeries.HasSubst a :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      cases i using Fin.cases with
      | zero => simp [a, zero_pow hm]
      | succ j => simp [a]
  ((MvPowerSeries.substAlgHom ha :
      MvPowerSeries (Fin (g + 1)) k →ₐ[k] MvPowerSeries (Fin (g + 1)) k)).toRingHom

lemma subst_expandT {m : ℕ} (hm : m ≠ 0) (f : MvPowerSeries (Fin (g + 1)) k)
    {u : PowerSeries k} {z : Fin g → PowerSeries k}
    (hu : PowerSeries.constantCoeff u = 0) (hz : ∀ i, PowerSeries.constantCoeff (z i) = 0) :
    MvPowerSeries.subst (Fin.cons u z : Fin (g + 1) → PowerSeries k) (expandT hm f) =
      MvPowerSeries.subst (Fin.cons (u ^ m) z : Fin (g + 1) → PowerSeries k) f := by
  let a : Fin (g + 1) → MvPowerSeries (Fin (g + 1)) k :=
    Fin.cons (MvPowerSeries.X 0 ^ m) (fun i : Fin g => MvPowerSeries.X i.succ)
  have h1 : MvPowerSeries.HasSubst a :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      cases i using Fin.cases with
      | zero => simp [a, zero_pow hm]
      | succ j => simp [a]
  have h2 : MvPowerSeries.HasSubst (Fin.cons u z : Fin (g + 1) → PowerSeries k) :=
    FormalGroupLaw.hasSubst_ps (Chart.cons_zero hu hz)
  have hcomp := congrFun (MvPowerSeries.subst_comp_subst h1 h2) f
  simp only [Function.comp_apply] at hcomp
  have hexp : expandT hm f = MvPowerSeries.subst a f := by
    unfold expandT
    exact MvPowerSeries.substAlgHom_apply h1 f
  rw [hexp, hcomp]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [a, Fin.cons_zero]
    rw [← MvPowerSeries.substAlgHom_apply h2, map_pow, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_X h2, Fin.cons_zero]
  | succ j =>
    simp only [a, Fin.cons_succ, MvPowerSeries.subst_X h2]

end PackSeries

/-! ## Formal evaluation on `K̄ ⊗_R A` and linear-system descent (§3, Equations) -/

section ChartAndDescent

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
variable [TopologicalSpace k] [DiscreteTopology k] {g : ℕ} {Φ : FormalGroupLaw k (Fin g)}

lemma constantCoeff_levCoord (n : ℕ) (x : FormalPointsInf Φ)
    (hx : (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[n] x ∈ FormalPointsInf.PR Φ) (i : Fin g) :
    PowerSeries.constantCoeff (FormalPointsInf.levCoord n x i) = 0 := by
  obtain ⟨z, hz⟩ := hx
  change PowerSeries.constantCoeff (FormalPointsInf.coord ((⇑FormalPointsInf.frobInf)^[n] x) i) = 0
  rw [← hz, FormalPointsInf.coord_ofR]
  exact z.zero_const i

lemma hasSubst_level (n : ℕ) (x : FormalPointsInf Φ)
    (hx : (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[n] x ∈ FormalPointsInf.PR Φ) :
    MvPowerSeries.HasSubst
      (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ n))
        (FormalPointsInf.levCoord n x) : Fin (g + 1) → PowerSeries k) :=
  FormalGroupLaw.hasSubst_ps (Chart.cons_zero
    (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (pow_ne_zero n Fintype.card_ne_zero)])
    (constantCoeff_levCoord n x hx))

omit [Fact p.Prime] [CharP k p] [TopologicalSpace k] [DiscreteTopology k] in
lemma expand_card_pow (m : ℕ) (f : PowerSeries k) :
    PowerSeries.expand (Fintype.card k ^ m) (pow_ne_zero m Fintype.card_ne_zero) f =
      f ^ (Fintype.card k ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : PowerSeries.expand (Fintype.card k ^ (m + 1))
        (pow_ne_zero (m + 1) Fintype.card_ne_zero) f =
        PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero
          (PowerSeries.expand (Fintype.card k ^ m) (pow_ne_zero m Fintype.card_ne_zero) f) := by
      apply PowerSeries.ext
      intro d
      by_cases hq : Fintype.card k ∣ d
      · obtain ⟨r, rfl⟩ := hq
        rw [PowerSeries.coeff_expand_mul]
        by_cases hqm : Fintype.card k ^ m ∣ r
        · obtain ⟨s, rfl⟩ := hqm
          rw [PowerSeries.coeff_expand_mul]
          have heq : Fintype.card k * (Fintype.card k ^ m * s) = Fintype.card k ^ (m + 1) * s := by
            rw [pow_succ', mul_assoc]
          rw [heq, PowerSeries.coeff_expand_mul]
        · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hqm]
          have hnd : ¬ Fintype.card k ^ (m + 1) ∣ Fintype.card k * r := by
            intro ⟨s, hs⟩
            apply hqm
            refine ⟨s, Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := k)) ?_⟩
            simpa [pow_succ', mul_assoc] using hs
          rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hnd]
      · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hq]
        have hnd : ¬ Fintype.card k ^ (m + 1) ∣ d := fun ⟨s, hs⟩ =>
          hq ⟨Fintype.card k ^ m * s, by simpa [pow_succ', mul_assoc] using hs⟩
        rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hnd]
    rw [hmul, ih, FiniteField.PowerSeries.expand_card, ← pow_mul, pow_succ]

/-- Level-`n` evaluation `A →ₐ[R] K̄` of a formal coordinate hom `θ : A →ₐ[R] R[[Z]]` at `x ∈ 𝒫(R_n)`. -/
noncomputable def evalAtLevel {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (n : ℕ) (x : FormalPointsInf Φ)
    (hx : (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[n] x ∈ FormalPointsInf.PR Φ) :
    A →ₐ[PowerSeries k] LocalKbar k where
  toFun a :=
    ιR p k n (MvPowerSeries.subst
      (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ n)) (FormalPointsInf.levCoord n x))
      (packRingHom (θ a)))
  map_one' := by
    have hsub := hasSubst_level n x hx
    rw [map_one, map_one, ← MvPowerSeries.substAlgHom_apply hsub, map_one, map_one]
  map_mul' a b := by
    have hsub := hasSubst_level n x hx
    rw [map_mul, map_mul, ← MvPowerSeries.substAlgHom_apply hsub, map_mul, map_mul,
      MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply]
  map_zero' := by
    have hsub := hasSubst_level n x hx
    rw [map_zero, map_zero, ← MvPowerSeries.substAlgHom_apply hsub, map_zero, map_zero]
  map_add' a b := by
    have hsub := hasSubst_level n x hx
    rw [map_add, map_add, ← MvPowerSeries.substAlgHom_apply hsub, map_add, map_add,
      MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply]
  commutes' s := by
    rw [θ.commutes s]
    change ιR p k n (MvPowerSeries.subst
      (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ n)) (FormalPointsInf.levCoord n x))
      (packRingHom (MvPowerSeries.C s))) = algebraMap (PowerSeries k) (LocalKbar k) s
    rw [subst_packRingHom_C s (pow_ne_zero n Fintype.card_ne_zero) (constantCoeff_levCoord n x hx),
      expand_card_pow, ιR_pow_q_pow]

lemma frob_iter_mem_PR {n m : ℕ} (hnm : n ≤ m) (x : FormalPointsInf Φ)
    (hn : (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[n] x ∈ FormalPointsInf.PR Φ) :
    (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[m] x ∈ FormalPointsInf.PR Φ := by
  induction m, hnm using Nat.le_induction with
  | base => exact hn
  | succ j _ ihj =>
    rw [Function.iterate_succ_apply']
    obtain ⟨z, hz⟩ := ihj
    exact ⟨FormalPointsR.frobR Φ z, by rw [← hz]; rfl⟩

lemma evalAtLevel_succ {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (n : ℕ) (x : FormalPointsInf Φ)
    (hx : (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[n] x ∈ FormalPointsInf.PR Φ)
    (hx' : (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[n + 1] x ∈ FormalPointsInf.PR Φ)
    (a : A) :
    evalAtLevel (p := p) θ (n + 1) x hx' a = evalAtLevel (p := p) θ n x hx a := by
  change ιR p k (n + 1) (MvPowerSeries.subst
      (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ (n + 1))) (FormalPointsInf.levCoord (n + 1) x))
      (packRingHom (θ a))) =
    ιR p k n (MvPowerSeries.subst
      (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ n)) (FormalPointsInf.levCoord n x))
      (packRingHom (θ a)))
  have hcons : (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ (n + 1)))
      (FormalPointsInf.levCoord (n + 1) x) : Fin (g + 1) → PowerSeries k) =
      fun i => (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ n))
        (FormalPointsInf.levCoord n x) i) ^ Fintype.card k := by
    funext i
    cases i using Fin.cases with
    | zero => simp [pow_succ, pow_mul]
    | succ j =>
      simp only [Fin.cons_succ]
      have hsucc := congrFun (FormalPointsInf.levCoord_succ n x hx) j
      rw [hsucc, FiniteField.PowerSeries.expand_card]
  have hw : ∀ i, PowerSeries.constantCoeff
      ((Fin.cons (PowerSeries.X ^ (Fintype.card k ^ n))
        (FormalPointsInf.levCoord n x) : Fin (g + 1) → PowerSeries k) i) = 0 :=
    Chart.cons_zero
      (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)])
      (constantCoeff_levCoord n x hx)
  rw [hcons, subst_pow_card _ hw, ιR_succ_pow]

lemma evalAtLevel_eq_of_le {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    {n m : ℕ} (hnm : n ≤ m) (x : FormalPointsInf Φ)
    (hn : (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[n] x ∈ FormalPointsInf.PR Φ)
    (hm : (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[m] x ∈ FormalPointsInf.PR Φ) (a : A) :
    evalAtLevel (p := p) θ m x hm a = evalAtLevel (p := p) θ n x hn a := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hle ih =>
    have hmem := frob_iter_mem_PR hle x hn
    rw [evalAtLevel_succ θ m x hmem hm, ih hmem]

/-- Level-independent evaluation `A →ₐ[R] K̄` at any `x ∈ 𝒫(R_∞)`. -/
noncomputable def evalFormalA {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (x : FormalPointsInf Φ) : A →ₐ[PowerSeries k] LocalKbar k :=
  evalAtLevel (p := p) θ (FormalPointsInf.frobInf_pow_mem_range x).choose x
    (FormalPointsInf.frobInf_pow_mem_range x).choose_spec

lemma evalFormalA_eq_evalAtLevel {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (n : ℕ) (x : FormalPointsInf Φ)
    (hn : (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[n] x ∈ FormalPointsInf.PR Φ) (a : A) :
    evalFormalA (p := p) θ x a = evalAtLevel (p := p) θ n x hn a := by
  let n₀ := (FormalPointsInf.frobInf_pow_mem_range x).choose
  have hn₀ := (FormalPointsInf.frobInf_pow_mem_range x).choose_spec
  have hmax := frob_iter_mem_PR (le_max_right n₀ n) x hn
  exact (evalAtLevel_eq_of_le θ (le_max_left n₀ n) x hn₀ hmax a).symm.trans
    (evalAtLevel_eq_of_le θ (le_max_right n₀ n) x hn hmax a)

lemma evalFormalA_mem_KInf {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (x : FormalPointsInf Φ) (a : A) :
    evalFormalA (p := p) θ x a ∈ KInf p k :=
  ιR_mem_KInf p k _ _

/-- Evaluation `K̄ ⊗_R A →ₐ[K̄] K̄` at a formal point `x ∈ 𝒫(R_∞)`. -/
noncomputable def evalFormal {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (x : FormalPointsInf Φ) : (LocalKbar k ⊗[PowerSeries k] A) →ₐ[LocalKbar k] LocalKbar k :=
  let g : (LocalKbar k ⊗[PowerSeries k] A) →ₐ[PowerSeries k] LocalKbar k :=
    Algebra.TensorProduct.lift
      (AlgHom.id (PowerSeries k) (LocalKbar k))
      (evalFormalA (p := p) θ x)
      (fun _ _ => Commute.all _ _)
  { g.toRingHom with
    commutes' := fun c => by
      change g (c ⊗ₜ[PowerSeries k] 1) = c
      dsimp only [g]
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, mul_one] }

lemma evalFormal_tmul {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (x : FormalPointsInf Φ) (c : LocalKbar k) (a : A) :
    evalFormal (p := p) θ x (c ⊗ₜ[PowerSeries k] a) = c * evalFormalA (p := p) θ x a := by
  change (Algebra.TensorProduct.lift (AlgHom.id (PowerSeries k) (LocalKbar k))
    (evalFormalA (p := p) θ x) (fun _ _ => Commute.all _ _)) (c ⊗ₜ[PowerSeries k] a) = _
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]

/-- Restriction `K_∞ ⊗_R A →ₐ[K_∞] K_∞` of `evalFormal` to `K_∞`-coefficients. -/
noncomputable def evalFormalInf {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (x : FormalPointsInf Φ) : (KInf p k ⊗[PowerSeries k] A) →ₐ[KInf p k] KInf p k :=
  let fA : A →ₐ[PowerSeries k] KInf p k :=
    { (evalFormalA (p := p) θ x).toRingHom.codRestrict (KInf p k).toSubring
        (evalFormalA_mem_KInf (p := p) θ x) with
      commutes' := fun s => Subtype.ext ((evalFormalA (p := p) θ x).commutes s |>.trans
        (algebraMap_KInf_val p k s).symm) }
  let g : (KInf p k ⊗[PowerSeries k] A) →ₐ[PowerSeries k] KInf p k :=
    Algebra.TensorProduct.lift (AlgHom.id (PowerSeries k) (KInf p k)) fA
      (fun _ _ => Commute.all _ _)
  { g.toRingHom with
    commutes' := fun c => by
      change g (c ⊗ₜ[PowerSeries k] 1) = c
      dsimp only [g]
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, mul_one] }

lemma evalFormalInf_tmul_val {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (x : FormalPointsInf Φ) (c : KInf p k) (a : A) :
    ((evalFormalInf (p := p) θ x (c ⊗ₜ[PowerSeries k] a) : KInf p k) : LocalKbar k) =
      (c : LocalKbar k) * evalFormalA (p := p) θ x a := by
  let fA : A →ₐ[PowerSeries k] KInf p k :=
    { (evalFormalA (p := p) θ x).toRingHom.codRestrict (KInf p k).toSubring
        (evalFormalA_mem_KInf (p := p) θ x) with
      commutes' := fun s => Subtype.ext ((evalFormalA (p := p) θ x).commutes s |>.trans
        (algebraMap_KInf_val p k s).symm) }
  change (((Algebra.TensorProduct.lift (AlgHom.id (PowerSeries k) (KInf p k)) fA
    (fun _ _ => Commute.all _ _)) (c ⊗ₜ[PowerSeries k] a) : KInf p k) : LocalKbar k) = _
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]
  rfl

/-- Honest constant formal coordinate chart on an affine open neighborhood `Spec A` of the
identity section of a semiabelian scheme `𝒢/R` with generic fiber `G_Kbar` over `K̄` and
constant `g`-dimensional formal group law `Φ` over `k = 𝔽_q`. -/
structure ConstantFormalChart (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {g : ℕ} (Φ : FormalGroupLaw k (Fin g))
    (G_Kbar : SemiabelianVariety (LocalKbar k)) : Type 1 where
  /-- Coordinate ring `A` of an affine open neighborhood `𝒰 = Spec A` of the identity section over `R`. -/
  A : Type
  [instCommRingA : CommRing A]
  [instAlgebraA : Algebra (PowerSeries k) A]
  [instFiniteTypeA : Algebra.FiniteType (PowerSeries k) A]
  /-- Formal completion ring homomorphism `θ : A →ₐ[R] R[[Z_1, ..., Z_g]]` along the identity section. -/
  θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k)
  /-- Group embedding `𝒫(R_∞) ↪ G_Kbar(K̄)`. -/
  emb : FormalPointsInf Φ →+ SemiabelianVariety.RationalPoints G_Kbar
  emb_injective : Function.Injective emb
  /-- Every closed subvariety `X ⊆ G_Kbar(K̄)` is cut out on the affine neighborhood `𝒰_{K̄}` by an
  ideal `I ⊆ K̄ ⊗_R A`, evaluated on formal points via `evalFormal θ`. -/
  closed_cut_out : ∀ X : Set (SemiabelianVariety.RationalPoints G_Kbar), IsClosed X →
    ∃ I : Ideal (LocalKbar k ⊗[PowerSeries k] A),
      ∀ x : FormalPointsInf Φ, emb x ∈ X ↔ ∀ f ∈ I, evalFormal (p := p) θ x f = 0

attribute [instance] ConstantFormalChart.instCommRingA ConstantFormalChart.instAlgebraA
  ConstantFormalChart.instFiniteTypeA

end ChartAndDescent

end OrdinaryML.Honest
