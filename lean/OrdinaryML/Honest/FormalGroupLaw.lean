-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- `FormalGroupLaw` structure and `assocLeftFam`/`assocRightFam`/`hasSubst_*` adapted from
-- Michael Stoll's `ChabautyColeman.FormalGroupLaw` (Apache 2.0).
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import OrdinaryML.Proofs.Series

/-!
# Multidimensional commutative formal group laws and formal points over `R` and `R_∞`

This module defines:
* `FormalGroupLaw O ι`: an `ι`-dimensional commutative formal group law over a commutative ring `O`,
  given by power series `F : ι → MvPowerSeries (ι ⊕ ι) O` satisfying identity, commutativity,
  and associativity under `MvPowerSeries.subst` (adapted from `ChabautyColeman.FormalGroupLaw`).
* `FormalPointsR Φ`: for `k = 𝔽_q` and `Φ : FormalGroupLaw k (Fin g)`, the concrete group
  `𝒫(R) = { z : Fin g → PowerSeries k // ∀ i, constantCoeff (z i) = 0 }` with addition given
  by `Φ.F` and inverse constructed coefficient-by-coefficient by well-founded recursion on degree.
* `frobR Φ`: the injective Frobenius endomorphism `z ↦ (z_i ^ q)` on `𝒫(R)`.
* `FormalPointsInf Φ`: the concrete direct limit `𝒫(R_∞) = ⋃_{n ≥ 0} F^{-n} 𝒫(R)` along `frobR`,
  with its concrete `AddCommGroup` structure, Frobenius automorphism `frobInf : 𝒫(R_∞) ≃+ 𝒫(R_∞)`,
  and coordinate maps `coord` and `levCoord`.
-/

@[expose] public section

open MvPowerSeries
open scoped PowerSeries.WithPiTopology

namespace OrdinaryML.Honest

/-! ## Multidimensional commutative formal group laws -/

section Families

variable {O : Type*} [CommRing O] {ι : Type*}

/-- Substitution family embedding `F(X, Y)` into the first two of three blocks of variables. -/
noncomputable def assocLeftFam (F : ι → MvPowerSeries (ι ⊕ ι) O) :
    ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O :=
  Sum.elim
    (fun j => MvPowerSeries.subst
      (Sum.elim (fun a => MvPowerSeries.X (Sum.inl a))
        (fun b => MvPowerSeries.X (Sum.inr (Sum.inl b)))) (F j))
    (fun j => MvPowerSeries.X (Sum.inr (Sum.inr j)))

/-- Substitution family embedding `F(Y, Z)` into the last two of three blocks of variables. -/
noncomputable def assocRightFam (F : ι → MvPowerSeries (ι ⊕ ι) O) :
    ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O :=
  Sum.elim
    (fun j => MvPowerSeries.X (Sum.inl j))
    (fun j => MvPowerSeries.subst
      (Sum.elim (fun a => MvPowerSeries.X (Sum.inr (Sum.inl a)))
        (fun b => MvPowerSeries.X (Sum.inr (Sum.inr b)))) (F j))

end Families

/-- An `ι`-dimensional commutative formal group law over `O`: a family of power series `F i`
in two blocks of `ι` variables (`ι ⊕ ι`), satisfying `F(X, 0) = X`, `F(0, Y) = Y`,
`F(X, Y) = F(Y, X)`, and `F(F(X, Y), Z) = F(X, F(Y, Z))`.
(Adapted from `ChabautyColeman.FormalGroupLaw`, Apache 2.0.) -/
structure FormalGroupLaw (O : Type*) [CommRing O] (ι : Type*) where
  F : ι → MvPowerSeries (ι ⊕ ι) O
  zero_constantCoeff : ∀ i, MvPowerSeries.constantCoeff (F i) = 0
  add_zero' : ∀ i, MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X (fun _ => 0) : ι ⊕ ι → MvPowerSeries ι O) (F i) =
    MvPowerSeries.X i
  zero_add' : ∀ i, MvPowerSeries.subst
    (Sum.elim (fun _ => 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) (F i) =
    MvPowerSeries.X i
  comm' : ∀ i, MvPowerSeries.subst (fun s => MvPowerSeries.X s.swap) (F i) = F i
  assoc' : ∀ i, MvPowerSeries.subst (assocLeftFam F) (F i) =
    MvPowerSeries.subst (assocRightFam F) (F i)

namespace FormalGroupLaw

variable {O : Type*} [CommRing O] {ι : Type*} [Finite ι]

lemma hasSubst_unitR :
    MvPowerSeries.HasSubst
      (Sum.elim MvPowerSeries.X (fun _ => 0) : ι ⊕ ι → MvPowerSeries ι O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_unitL :
    MvPowerSeries.HasSubst
      (Sum.elim (fun _ => 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_swap :
    MvPowerSeries.HasSubst
      (fun s : ι ⊕ ι => (MvPowerSeries.X s.swap : MvPowerSeries (ι ⊕ ι) O)) :=
  hasSubst_of_constantCoeff_zero (fun _ => by simp)

lemma hasSubst_emb12 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι => MvPowerSeries.X (Sum.inl a))
        (fun b : ι => MvPowerSeries.X (Sum.inr (Sum.inl b))) :
        ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_emb23 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι => MvPowerSeries.X (Sum.inr (Sum.inl a)))
        (fun b : ι => MvPowerSeries.X (Sum.inr (Sum.inr b))) :
        ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_assocLeft (Φ : FormalGroupLaw O ι) :
    MvPowerSeries.HasSubst (assocLeftFam Φ.F) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · exact constantCoeff_subst_eq_zero (hasSubst_emb12 (O := O) (ι := ι))
      (by rintro (a | b) <;> simp) (Φ.zero_constantCoeff j)
  · exact MvPowerSeries.constantCoeff_X _

lemma hasSubst_assocRight (Φ : FormalGroupLaw O ι) :
    MvPowerSeries.HasSubst (assocRightFam Φ.F) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · exact MvPowerSeries.constantCoeff_X _
  · exact constantCoeff_subst_eq_zero (hasSubst_emb23 (O := O) (ι := ι))
      (by rintro (a | b) <;> simp) (Φ.zero_constantCoeff j)

/-- A finite family of power series with zero constant terms satisfies `HasSubst`. -/
lemma hasSubst_ps {σ : Type*} [Finite σ] {a : σ → PowerSeries O}
    (ha : ∀ s, PowerSeries.constantCoeff (a s) = 0) :
    MvPowerSeries.HasSubst a :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => ha s

/-- Helper: `Finsupp.degree d = 0 → d = 0`. -/
private lemma eq_zero_of_degree_eq_zero {σ : Type*} {d : σ →₀ ℕ} (h : d.degree = 0) : d = 0 := by
  ext s
  have hle : d s ≤ d.degree := by
    rw [Finsupp.degree]
    by_cases hs : s ∈ d.support
    · exact Finset.single_le_sum (f := fun x => d x) (fun _ _ => Nat.zero_le _) hs
    · rw [Finsupp.notMem_support_iff.mp hs]; exact Nat.zero_le _
  change d s = 0
  omega

/-- Helper: `Finsupp.degree d = 1 → ∃ s, d = Finsupp.single s 1`. -/
private lemma exists_single_of_degree_eq_one {σ : Type*} {d : σ →₀ ℕ} (h : d.degree = 1) :
    ∃ s : σ, d = Finsupp.single s 1 := by
  classical
  have hne : d ≠ 0 := fun h0 => by simp [h0] at h
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hspos : 1 ≤ d s := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
  have hsum : d s + ∑ t ∈ d.support.erase s, d t = 1 := by
    simpa [Finsupp.degree, Finsupp.sum] using (Finset.add_sum_erase d.support (fun x => d x) hs).trans h
  have hds : d s = 1 := by omega
  have hrest : ∑ t ∈ d.support.erase s, d t = 0 := by omega
  refine ⟨s, ?_⟩
  ext t
  by_cases hts : t = s
  · subst hts; simp [hds]
  · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h.symm hts)]
    by_cases ht : t ∈ d.support
    · exact (Finset.sum_eq_zero_iff.mp hrest) t (Finset.mem_erase.mpr ⟨hts, ht⟩)
    · exact Finsupp.notMem_support_iff.mp ht

/-- Linear coefficients of `F i`: `coeff (single (inl j) 1) (F i) = δ_{ij}`. -/
theorem coeff_single_inl [DecidableEq ι] (Φ : FormalGroupLaw O ι) (i j : ι) :
    MvPowerSeries.coeff (Finsupp.single (Sum.inl j) 1) (Φ.F i) = if i = j then 1 else 0 := by
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single j 1)) (Φ.add_zero' i)
  rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_subst (hasSubst_unitR (O := O) (ι := ι))] at h
  rw [finsum_eq_single _ (Finsupp.single (Sum.inl j) 1)] at h
  · rw [Finsupp.prod_single_index (by simp), pow_one, Sum.elim_inl, MvPowerSeries.coeff_X] at h
    simp only [↓reduceIte, smul_eq_mul, mul_one] at h
    have hif : (if Finsupp.single j 1 = Finsupp.single i 1 then (1 : O) else 0) =
        if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := fun he => by
          have := congrArg (fun f : ι →₀ ℕ => f j) he
          simp [Ne.symm hij] at this
        simp [hij, hne]
    rw [hif] at h
    exact h
  · intro d hd
    by_cases h1 : ∀ s : ι, d (Sum.inr s) = 0
    · have hprod : (d.prod fun s e =>
          (Sum.elim MvPowerSeries.X (fun _ => (0 : MvPowerSeries ι O)) s) ^ e) =
          MvPowerSeries.monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) 1 := by
        classical
        have hsupp : ∀ s ∈ d.support, ∃ a, s = Sum.inl a := by
          intro s hs
          cases s with
          | inl a => exact ⟨a, rfl⟩
          | inr b => exact absurd (h1 b) (Finsupp.mem_support_iff.mp hs)
        rw [Finsupp.prod]
        have hcomap : (d.comapDomain Sum.inl Sum.inl_injective.injOn).support.image Sum.inl =
            d.support := by
          ext s
          simp only [Finset.mem_image, Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hs
            obtain ⟨a, rfl⟩ := hsupp s (Finsupp.mem_support_iff.mpr hs)
            exact ⟨a, hs, rfl⟩
        have hprod1 : (∏ a ∈ d.support,
            Sum.elim (MvPowerSeries.X (R := O)) (fun _ => 0) a ^ d a) =
            ∏ a ∈ (d.comapDomain Sum.inl Sum.inl_injective.injOn).support,
              (MvPowerSeries.X a : MvPowerSeries ι O) ^ d (Sum.inl a) := by
          conv_lhs => rw [← hcomap]
          rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl_injective h)]
          simp only [Sum.elim_inl]
        rw [hprod1]
        have hmono : ∀ (s : Finset ι) (f : ι → ℕ),
            (∏ a ∈ s, (MvPowerSeries.X a : MvPowerSeries ι O) ^ f a) =
            MvPowerSeries.monomial (∑ a ∈ s, Finsupp.single a (f a)) 1 := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp [MvPowerSeries.monomial_zero_eq_C]
          | @insert a s has ih =>
            rw [Finset.prod_insert has, Finset.sum_insert has, ih]
            rw [show (MvPowerSeries.X a : MvPowerSeries ι O) ^ f a =
                MvPowerSeries.monomial (Finsupp.single a (f a)) 1 by
              rw [MvPowerSeries.X, MvPowerSeries.monomial_pow, one_pow, Finsupp.smul_single,
                smul_eq_mul, mul_one]]
            rw [MvPowerSeries.monomial_mul_monomial, mul_one]
        rw [hmono]
        apply congrArg (fun m => MvPowerSeries.monomial m (1 : O))
        ext a
        rw [Finsupp.finsetSum_apply, Finsupp.comapDomain_apply]
        by_cases ha : d (Sum.inl a) = 0
        · rw [ha]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hba : b = a
          · subst hba; simp [ha]
          · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hba)]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba
            rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hba)]
          · intro hmem; exact absurd (Finsupp.mem_support_iff.mpr (by simpa using ha)) hmem
      rw [hprod, MvPowerSeries.coeff_monomial]
      split_ifs with heq
      · exfalso
        apply hd
        ext s
        cases s with
        | inl a =>
          have := congrArg (fun f : ι →₀ ℕ => f a) heq
          simpa [Finsupp.comapDomain_apply, Finsupp.single_apply] using this.symm
        | inr b => simp [h1 b]
      · simp
    · push Not at h1
      obtain ⟨b, hb⟩ := h1
      have h0 : (d.prod fun s e =>
          (Sum.elim MvPowerSeries.X (fun _ => (0 : MvPowerSeries ι O)) s) ^ e) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hb) (by simp [zero_pow hb])
      rw [h0, map_zero, smul_zero]

/-- Linear coefficients of `F i`: `coeff (single (inr j) 1) (F i) = δ_{ij}`. -/
theorem coeff_single_inr [DecidableEq ι] (Φ : FormalGroupLaw O ι) (i j : ι) :
    MvPowerSeries.coeff (Finsupp.single (Sum.inr j) 1) (Φ.F i) = if i = j then 1 else 0 := by
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single (Sum.inl j) 1)) (Φ.comm' i)
  rw [Φ.coeff_single_inl i j] at h
  rw [MvPowerSeries.coeff_subst (hasSubst_swap (O := O) (ι := ι))] at h
  rw [finsum_eq_single _ (Finsupp.single (Sum.inr j) 1)] at h
  · rw [Finsupp.prod_single_index (by simp), pow_one, Sum.swap_inr, MvPowerSeries.coeff_X] at h
    simp only [↓reduceIte, smul_eq_mul, mul_one] at h
    exact h
  · intro d hd
    have hprod : (d.prod fun s e => (MvPowerSeries.X s.swap : MvPowerSeries (ι ⊕ ι) O) ^ e) =
        MvPowerSeries.monomial (d.mapDomain Sum.swap) 1 := by
      classical
      rw [Finsupp.prod]
      have hmono : ∀ (s : Finset (ι ⊕ ι)) (f : ι ⊕ ι → ℕ),
          (∏ a ∈ s, (MvPowerSeries.X a.swap : MvPowerSeries (ι ⊕ ι) O) ^ f a) =
          MvPowerSeries.monomial (∑ a ∈ s, Finsupp.single a.swap (f a)) 1 := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [MvPowerSeries.monomial_zero_eq_C]
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.sum_insert has, ih]
          rw [show (MvPowerSeries.X a.swap : MvPowerSeries (ι ⊕ ι) O) ^ f a =
              MvPowerSeries.monomial (Finsupp.single a.swap (f a)) 1 by
            rw [MvPowerSeries.X, MvPowerSeries.monomial_pow, one_pow, Finsupp.smul_single,
              smul_eq_mul, mul_one]]
          rw [MvPowerSeries.monomial_mul_monomial, mul_one]
      rw [hmono]
      exact congrArg (fun m => MvPowerSeries.monomial m (1 : O)) rfl
    rw [hprod, MvPowerSeries.coeff_monomial]
    split_ifs with heq
    · exfalso
      apply hd
      have hinv : (d.mapDomain Sum.swap).mapDomain Sum.swap = d := by
        rw [← Finsupp.mapDomain_comp]
        have : Sum.swap ∘ Sum.swap = (id : ι ⊕ ι → ι ⊕ ι) := by ext s; cases s <;> rfl
        rw [this, Finsupp.mapDomain_id]
      rw [← hinv, ← heq, Finsupp.mapDomain_single]
      rfl
    · simp

/-- Power-series coefficient congruence: if `a, b` agree on coefficients `< n`, so do `a^e, b^e`. -/
lemma coeff_pow_congr_lt {a b : PowerSeries O} {n : ℕ}
    (h : ∀ m < n, PowerSeries.coeff m a = PowerSeries.coeff m b) :
    ∀ (e : ℕ) {m : ℕ}, m < n → PowerSeries.coeff m (a ^ e) = PowerSeries.coeff m (b ^ e)
  | 0, _, _ => rfl
  | e + 1, m, hm => by
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_pow_congr_lt h e (by omega), h p.2 (by omega)]

/-- If `a` has zero constant term, `coeff m (a ^ e) = 0` whenever `m < e`. -/
lemma coeff_pow_eq_zero_of_lt {a : PowerSeries O} (ha : PowerSeries.constantCoeff a = 0) :
    ∀ (e m : ℕ), m < e → PowerSeries.coeff m (a ^ e) = 0
  | 0, _, hm => by omega
  | e + 1, m, hm => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, ha, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt ha e p.1 (by omega), zero_mul]

/-- If `a` has zero constant term, `coeff m (d.prod (a ^ ·)) = 0` when `m < d.degree`. -/
lemma coeff_finsuppProd_eq_zero_of_lt {σ : Type*} [DecidableEq σ] {a : σ → PowerSeries O}
    (ha : ∀ s, PowerSeries.constantCoeff (a s) = 0) (d : σ →₀ ℕ) :
    ∀ {m : ℕ}, m < d.degree →
      PowerSeries.coeff m (d.prod fun s e => a s ^ e) = 0 := by
  induction d using Finsupp.induction with
  | zero => intro m hm; simp at hm
  | single_add s e d hsd he ih =>
    intro m hm
    rw [Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), PowerSeries.coeff_mul]
    have hdeg : (Finsupp.single s e + d).degree = e + d.degree := by
      rw [map_add, Finsupp.degree_single]
    rw [hdeg] at hm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 < e
    · rw [coeff_pow_eq_zero_of_lt (ha s) e p.1 h1, zero_mul]
    · rw [ih (by omega), mul_zero]

/-- If `a, b` have zero constant term and agree on coefficients `< n`, and `d.degree ≥ 2`,
then `coeff n (d.prod (a ^ ·)) = coeff n (d.prod (b ^ ·))`! -/
lemma coeff_finsuppProd_congr_of_degree_ge_two {σ : Type*} [DecidableEq σ]
    {a b : σ → PowerSeries O}
    (ha : ∀ s, PowerSeries.constantCoeff (a s) = 0)
    (hb : ∀ s, PowerSeries.constantCoeff (b s) = 0) {n : ℕ}
    (h : ∀ s, ∀ m < n, PowerSeries.coeff m (a s) = PowerSeries.coeff m (b s))
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) :
    PowerSeries.coeff n (d.prod fun s e => a s ^ e) =
      PowerSeries.coeff n (d.prod fun s e => b s ^ e) := by
  have hlt : ∀ (d' : σ →₀ ℕ) {m : ℕ}, m < n →
      PowerSeries.coeff m (d'.prod fun s e => a s ^ e) =
        PowerSeries.coeff m (d'.prod fun s e => b s ^ e) := by
    intro d'
    induction d' using Finsupp.induction with
    | zero => intro _ _; rfl
    | single_add s e d'' _ _ ih =>
      intro m hm
      rw [Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (by simp),
        Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (by simp),
        PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [coeff_pow_congr_lt (h s) e (by omega), ih (by omega)]
  have hpow2 : ∀ (s : σ) (e : ℕ), 2 ≤ e →
      PowerSeries.coeff n (a s ^ e) = PowerSeries.coeff n (b s ^ e) := by
    intro s e he
    cases e with
    | zero => omega
    | succ e' =>
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, coeff_pow_eq_zero_of_lt (ha s) e' 0 (by omega),
            coeff_pow_eq_zero_of_lt (hb s) e' 0 (by omega), zero_mul, zero_mul]
      · by_cases hp2 : p.2 = 0
        · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, ha s, hb s, mul_zero, mul_zero]
        · rw [coeff_pow_congr_lt (h s) e' (by omega), h s p.2 (by omega)]
  induction d using Finsupp.induction with
  | zero => simp at hd
  | single_add s e d' hsd he ih =>
    rw [Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp),
      Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp),
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    have hdeg : (Finsupp.single s e + d').degree = e + d'.degree := by
      rw [map_add, Finsupp.degree_single]
    rw [hdeg] at hd
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, coeff_pow_eq_zero_of_lt (ha s) e 0 (Nat.pos_of_ne_zero he),
          coeff_pow_eq_zero_of_lt (hb s) e 0 (Nat.pos_of_ne_zero he), zero_mul, zero_mul]
    · by_cases hp2 : p.2 = 0
      · by_cases hd' : d'.degree = 0
        · have he2 : 2 ≤ e := by omega
          have hd'0 : d' = 0 := eq_zero_of_degree_eq_zero hd'
          subst hd'0
          simp only [Finsupp.prod_zero_index, PowerSeries.coeff_one, hp2, ite_true, mul_one]
          have hp1n : p.1 = n := by omega
          rw [hp1n]
          exact hpow2 s e he2
        · rw [hp2, coeff_finsuppProd_eq_zero_of_lt ha d' (Nat.pos_of_ne_zero hd'),
              coeff_finsuppProd_eq_zero_of_lt hb d' (Nat.pos_of_ne_zero hd'), mul_zero, mul_zero]
      · rw [coeff_pow_congr_lt (h s) e (by omega), hlt d' (by omega)]

/-- Suppose all coordinates of x, y and y′ have zero constant terms.
If y and y′ agree on coefficients of degrees below n, then
`coeff n (subst (x, y) (Φ.F i)) - coeff n (y i) = coeff n (subst (x, y') (Φ.F i)) - coeff n (y' i)`. -/
theorem coeff_subst_F_congr [DecidableEq ι] (Φ : FormalGroupLaw O ι)
    {x y y' : ι → PowerSeries O}
    (hx : ∀ s, PowerSeries.constantCoeff (x s) = 0)
    (hy : ∀ s, PowerSeries.constantCoeff (y s) = 0)
    (hy' : ∀ s, PowerSeries.constantCoeff (y' s) = 0) {n : ℕ}
    (heq : ∀ s, ∀ m < n, PowerSeries.coeff m (y s) = PowerSeries.coeff m (y' s)) (i : ι) :
    PowerSeries.coeff n (MvPowerSeries.subst (Sum.elim x y) (Φ.F i)) - PowerSeries.coeff n (y i) =
      PowerSeries.coeff n (MvPowerSeries.subst (Sum.elim x y') (Φ.F i)) -
        PowerSeries.coeff n (y' i) := by
  have hxy : MvPowerSeries.HasSubst (Sum.elim x y) :=
    hasSubst_ps (by rintro (s | s); exact hx s; exact hy s)
  have hxy' : MvPowerSeries.HasSubst (Sum.elim x y') :=
    hasSubst_ps (by rintro (s | s); exact hx s; exact hy' s)
  have hsub1 : PowerSeries.coeff n (MvPowerSeries.subst (Sum.elim x y) (Φ.F i)) =
      ∑ᶠ d : ι ⊕ ι →₀ ℕ, MvPowerSeries.coeff d (Φ.F i) *
        PowerSeries.coeff n (d.prod fun s e => Sum.elim x y s ^ e) := by
    simpa [PowerSeries.coeff, smul_eq_mul] using
      MvPowerSeries.coeff_subst hxy (Φ.F i) (Finsupp.single () n)
  have hsub2 : PowerSeries.coeff n (MvPowerSeries.subst (Sum.elim x y') (Φ.F i)) =
      ∑ᶠ d : ι ⊕ ι →₀ ℕ, MvPowerSeries.coeff d (Φ.F i) *
        PowerSeries.coeff n (d.prod fun s e => Sum.elim x y' s ^ e) := by
    simpa [PowerSeries.coeff, smul_eq_mul] using
      MvPowerSeries.coeff_subst hxy' (Φ.F i) (Finsupp.single () n)
  rw [hsub1, hsub2]
  have hfin1 : (Function.support fun d : ι ⊕ ι →₀ ℕ =>
      MvPowerSeries.coeff d (Φ.F i) *
        PowerSeries.coeff n (d.prod fun s e => Sum.elim x y s ^ e)).Finite := by
    refine (MvPowerSeries.coeff_subst_finite hxy (Φ.F i) (Finsupp.single () n)).subset ?_
    intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd ⊢
    exact hd
  have hfin2 : (Function.support fun d : ι ⊕ ι →₀ ℕ =>
      MvPowerSeries.coeff d (Φ.F i) *
        PowerSeries.coeff n (d.prod fun s e => Sum.elim x y' s ^ e)).Finite := by
    refine (MvPowerSeries.coeff_subst_finite hxy' (Φ.F i) (Finsupp.single () n)).subset ?_
    intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd ⊢
    exact hd
  let S : Finset (ι ⊕ ι →₀ ℕ) :=
    (hfin1.union hfin2).toFinset ∪ {Finsupp.single (Sum.inr i) 1}
  have hs1 : (∑ᶠ d, MvPowerSeries.coeff d (Φ.F i) *
      PowerSeries.coeff n (d.prod fun s e => Sum.elim x y s ^ e)) =
      ∑ d ∈ S, MvPowerSeries.coeff d (Φ.F i) *
        PowerSeries.coeff n (d.prod fun s e => Sum.elim x y s ^ e) := by
    rw [finsum_eq_sum_of_support_subset]
    intro d hd
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ ((hfin1.union hfin2).mem_toFinset.mpr (Or.inl hd)))
  have hs2 : (∑ᶠ d, MvPowerSeries.coeff d (Φ.F i) *
      PowerSeries.coeff n (d.prod fun s e => Sum.elim x y' s ^ e)) =
      ∑ d ∈ S, MvPowerSeries.coeff d (Φ.F i) *
        PowerSeries.coeff n (d.prod fun s e => Sum.elim x y' s ^ e) := by
    rw [finsum_eq_sum_of_support_subset]
    intro d hd
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ ((hfin1.union hfin2).mem_toFinset.mpr (Or.inr hd)))
  rw [hs1, hs2]
  have hmem : Finsupp.single (Sum.inr i) 1 ∈ S :=
    Finset.mem_union_right _ (Finset.mem_singleton_self _)
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hterm1 : MvPowerSeries.coeff (Finsupp.single (Sum.inr i) 1) (Φ.F i) *
      PowerSeries.coeff n ((Finsupp.single (Sum.inr i) 1).prod fun s e => Sum.elim x y s ^ e) =
      PowerSeries.coeff n (y i) := by
    rw [Φ.coeff_single_inr i i, Finsupp.prod_single_index (by simp), pow_one, Sum.elim_inr]
    simp
  have hterm2 : MvPowerSeries.coeff (Finsupp.single (Sum.inr i) 1) (Φ.F i) *
      PowerSeries.coeff n ((Finsupp.single (Sum.inr i) 1).prod fun s e => Sum.elim x y' s ^ e) =
      PowerSeries.coeff n (y' i) := by
    rw [Φ.coeff_single_inr i i, Finsupp.prod_single_index (by simp), pow_one, Sum.elim_inr]
    simp
  rw [hterm1, hterm2, add_sub_cancel_left, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdne : d ≠ Finsupp.single (Sum.inr i) 1 := (Finset.mem_erase.mp hd).1
  by_cases hdeg0 : d.degree = 0
  · have hd0 : d = 0 := eq_zero_of_degree_eq_zero hdeg0
    subst hd0
    have h0 : MvPowerSeries.coeff 0 (Φ.F i) = 0 := Φ.zero_constantCoeff i
    rw [h0, zero_mul, zero_mul]
  · by_cases hdeg1 : d.degree = 1
    · obtain ⟨s, rfl⟩ := exists_single_of_degree_eq_one hdeg1
      cases s with
      | inl j => rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
          Sum.elim_inl, Sum.elim_inl]
      | inr j =>
        have hij : i ≠ j := fun h => hdne (by subst h; rfl)
        rw [Φ.coeff_single_inr i j, ite_eq_right_iff.mpr (fun h => absurd h hij), zero_mul, zero_mul]
    · have hdeg2 : 2 ≤ d.degree := by omega
      congr 1
      exact coeff_finsuppProd_congr_of_degree_ge_two
        (by rintro (s | s); exact hx s; exact hy s)
        (by rintro (s | s); exact hx s; exact hy' s)
        (by rintro (s | s) m hm; rfl; exact heq s m hm) d hdeg2

/-- When `x` and `y` have zero constant terms and vanish in degrees `< n`, `coeff n (subst (x, y) (Φ.F i)) = coeff n (x i) + coeff n (y i)`. -/
theorem coeff_subst_F_of_vanish_lt [DecidableEq ι] (Φ : FormalGroupLaw O ι)
    {x y : ι → PowerSeries O}
    (hx : ∀ s, PowerSeries.constantCoeff (x s) = 0)
    (hy : ∀ s, PowerSeries.constantCoeff (y s) = 0) {n : ℕ}
    (hxn : ∀ s, ∀ m < n, PowerSeries.coeff m (x s) = 0)
    (hyn : ∀ s, ∀ m < n, PowerSeries.coeff m (y s) = 0) (i : ι) :
    PowerSeries.coeff n (MvPowerSeries.subst (Sum.elim x y) (Φ.F i)) =
      PowerSeries.coeff n (x i) + PowerSeries.coeff n (y i) := by
  have _ := hxn
  have h1 := Φ.coeff_subst_F_congr hx hy (fun _ => map_zero _) (n := n)
    (fun s m hm => by rw [hyn s m hm, map_zero]) i
  rw [map_zero, sub_zero] at h1
  have h2 : MvPowerSeries.subst (Sum.elim x (fun _ => (0 : PowerSeries O))) (Φ.F i) = x i := by
    have hcomp := congrFun (MvPowerSeries.subst_comp_subst
      (a := (Sum.elim MvPowerSeries.X (fun _ => 0) : ι ⊕ ι → MvPowerSeries ι O))
      (b := x) (hasSubst_unitR (O := O) (ι := ι)) (hasSubst_ps hx)) (Φ.F i)
    simp only [Function.comp_apply, Φ.add_zero' i, MvPowerSeries.subst_X (hasSubst_ps hx)] at hcomp
    have hfun : (fun s => MvPowerSeries.subst x
        ((Sum.elim MvPowerSeries.X (fun _ => 0) : ι ⊕ ι → MvPowerSeries ι O) s)) =
        Sum.elim x (fun _ => 0) := by
      funext s
      cases s with
      | inl j => simp [MvPowerSeries.subst_X (hasSubst_ps hx)]
      | inr j =>
        simp only [Sum.elim_inr]
        rw [← MvPowerSeries.substAlgHom_apply (hasSubst_ps hx), map_zero]
    rw [hfun] at hcomp
    exact hcomp.symm
  rw [h2] at h1
  rw [sub_eq_iff_eq_add.mp h1, add_comm]

end FormalGroupLaw

/-! ## Concrete group of formal points `𝒫(R)` and `𝒫(R_∞)` -/

section FormalPoints

variable {k : Type} [Field k] {g : ℕ}

/-- `𝒫(R) = { z : Fin g → k[[t]] // ∀ i, constantCoeff (z i) = 0 }` with group law given by `Φ`. -/
structure FormalPointsR (Φ : FormalGroupLaw k (Fin g)) where
  val : Fin g → PowerSeries k
  zero_const : ∀ i, PowerSeries.constantCoeff (val i) = 0

namespace FormalPointsR

variable {Φ : FormalGroupLaw k (Fin g)}

@[ext]
theorem ext {x y : FormalPointsR Φ} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; exact funext h

instance : Zero (FormalPointsR Φ) where
  zero := ⟨0, fun _ => map_zero _⟩

@[simp] lemma val_zero : (0 : FormalPointsR Φ).val = 0 := rfl

lemma hasSubst_pair (x y : FormalPointsR Φ) :
    MvPowerSeries.HasSubst (Sum.elim x.val y.val) :=
  FormalGroupLaw.hasSubst_ps fun s => by
    cases s with
    | inl j => exact x.zero_const j
    | inr j => exact y.zero_const j

noncomputable instance : Add (FormalPointsR Φ) where
  add x y := ⟨fun i => MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i), fun i =>
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair x y)
      (fun s => by cases s with | inl j => exact x.zero_const j | inr j => exact y.zero_const j)
      (Φ.zero_constantCoeff i)⟩

@[simp] lemma val_add (x y : FormalPointsR Φ) (i : Fin g) :
    (x + y).val i = MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i) := rfl

theorem add_zero_R (x : FormalPointsR Φ) : x + 0 = x := by
  apply FormalPointsR.ext
  intro i
  have hcomp := congrFun (MvPowerSeries.subst_comp_subst
    (a := (Sum.elim MvPowerSeries.X (fun _ => 0) : Fin g ⊕ Fin g → MvPowerSeries (Fin g) k))
    (b := x.val) (FormalGroupLaw.hasSubst_unitR (O := k) (ι := Fin g))
    (FormalGroupLaw.hasSubst_ps x.zero_const)) (Φ.F i)
  simp only [Function.comp_apply, Φ.add_zero' i,
    MvPowerSeries.subst_X (FormalGroupLaw.hasSubst_ps x.zero_const)] at hcomp
  have hfun : (fun s => MvPowerSeries.subst x.val
      ((Sum.elim MvPowerSeries.X (fun _ => 0) : Fin g ⊕ Fin g → MvPowerSeries (Fin g) k) s)) =
      Sum.elim x.val (0 : Fin g → PowerSeries k) := by
    funext s
    cases s with
    | inl j => simp [MvPowerSeries.subst_X (FormalGroupLaw.hasSubst_ps x.zero_const)]
    | inr j =>
      simp only [Sum.elim_inr, Pi.zero_apply]
      rw [← MvPowerSeries.substAlgHom_apply (FormalGroupLaw.hasSubst_ps x.zero_const), map_zero]
  rw [hfun] at hcomp
  exact hcomp.symm

theorem add_comm_R (x y : FormalPointsR Φ) : x + y = y + x := by
  apply FormalPointsR.ext
  intro i
  have hxy := hasSubst_pair x y
  have hcomp := congrFun (MvPowerSeries.subst_comp_subst
    (a := fun s : Fin g ⊕ Fin g => (MvPowerSeries.X s.swap : MvPowerSeries (Fin g ⊕ Fin g) k))
    (b := Sum.elim x.val y.val)
    (FormalGroupLaw.hasSubst_swap (O := k) (ι := Fin g)) hxy) (Φ.F i)
  simp only [Function.comp_apply, Φ.comm' i] at hcomp
  have hfun : (fun s : Fin g ⊕ Fin g => MvPowerSeries.subst (Sum.elim x.val y.val)
      (MvPowerSeries.X s.swap : MvPowerSeries (Fin g ⊕ Fin g) k)) = Sum.elim y.val x.val := by
    funext s
    cases s with
    | inl j => simp [MvPowerSeries.subst_X hxy]
    | inr j => simp [MvPowerSeries.subst_X hxy]
  rw [hfun] at hcomp
  exact hcomp

theorem zero_add_R (x : FormalPointsR Φ) : 0 + x = x := by
  rw [add_comm_R, add_zero_R]

theorem add_assoc_R (x y z : FormalPointsR Φ) : x + y + z = x + (y + z) := by
  apply FormalPointsR.ext
  intro i
  let xyz : Fin g ⊕ Fin g ⊕ Fin g → PowerSeries k := Sum.elim x.val (Sum.elim y.val z.val)
  have hxyz : MvPowerSeries.HasSubst xyz :=
    FormalGroupLaw.hasSubst_ps fun s => by
      rcases s with j | j | j
      · exact x.zero_const j
      · exact y.zero_const j
      · exact z.zero_const j
  have hL := congrFun (MvPowerSeries.subst_comp_subst (Φ.hasSubst_assocLeft) hxyz) (Φ.F i)
  have hR := congrFun (MvPowerSeries.subst_comp_subst (Φ.hasSubst_assocRight) hxyz) (Φ.F i)
  simp only [Function.comp_apply] at hL hR
  rw [Φ.assoc' i] at hL
  have hfunL : (fun s => MvPowerSeries.subst xyz (assocLeftFam Φ.F s)) =
      Sum.elim (x + y).val z.val := by
    funext s
    cases s with
    | inl j =>
      simp only [assocLeftFam, Sum.elim_inl, val_add]
      have hsub := congrFun (MvPowerSeries.subst_comp_subst
        (FormalGroupLaw.hasSubst_emb12 (O := k) (ι := Fin g)) hxyz) (Φ.F j)
      simp only [Function.comp_apply] at hsub
      rw [hsub]
      congr 1
      funext t
      cases t <;> simp [xyz, MvPowerSeries.subst_X hxyz]
    | inr j => simp [assocLeftFam, xyz, MvPowerSeries.subst_X hxyz]
  have hfunR : (fun s => MvPowerSeries.subst xyz (assocRightFam Φ.F s)) =
      Sum.elim x.val (y + z).val := by
    funext s
    cases s with
    | inl j => simp [assocRightFam, xyz, MvPowerSeries.subst_X hxyz]
    | inr j =>
      simp only [assocRightFam, Sum.elim_inr, val_add]
      have hsub := congrFun (MvPowerSeries.subst_comp_subst
        (FormalGroupLaw.hasSubst_emb23 (O := k) (ι := Fin g)) hxyz) (Φ.F j)
      simp only [Function.comp_apply] at hsub
      rw [hsub]
      congr 1
      funext t
      cases t <;> simp [xyz, MvPowerSeries.subst_X hxyz]
  rw [hfunL] at hL
  rw [hfunR] at hR
  exact hL.symm.trans hR

/-- Well-founded recursive construction of the `n`-th coefficient tuple of `-x` in `𝒫(R)`. -/
noncomputable def negCoeff (x : FormalPointsR Φ) : ℕ → Fin g → k
  | 0 => 0
  | n + 1 =>
    let y_prev : Fin g → PowerSeries k :=
      fun j => PowerSeries.mk fun m => if _h : m < n + 1 then negCoeff x m j else 0
    fun i => -(PowerSeries.coeff (n + 1) (MvPowerSeries.subst (Sum.elim x.val y_prev) (Φ.F i)))

lemma negCoeff_zero (x : FormalPointsR Φ) : negCoeff x 0 = 0 := by
  simp [negCoeff]

lemma negCoeff_succ (x : FormalPointsR Φ) (n : ℕ) (i : Fin g) :
    negCoeff x (n + 1) i =
      -(PowerSeries.coeff (n + 1)
        (MvPowerSeries.subst (Sum.elim x.val (fun j =>
          PowerSeries.mk fun m => if m < n + 1 then negCoeff x m j else 0)) (Φ.F i))) := by
  simp [negCoeff]

noncomputable instance : Neg (FormalPointsR Φ) where
  neg x := ⟨fun i => PowerSeries.mk (fun n => negCoeff x n i), fun i => by
    simp [negCoeff_zero]⟩

theorem add_neg_cancel_R (x : FormalPointsR Φ) : x + (-x) = 0 := by
  apply FormalPointsR.ext
  intro i
  apply PowerSeries.ext
  intro n
  rw [val_add, val_zero, Pi.zero_apply, map_zero]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact (x + (-x)).zero_const i
  | succ n =>
    let y_prev : Fin g → PowerSeries k :=
      fun j => PowerSeries.mk fun m => if m < n + 1 then negCoeff x m j else 0
    have hyp : ∀ j, PowerSeries.constantCoeff (y_prev j) = 0 := fun j => by
      simp [y_prev, negCoeff_zero]
    have hcongr := Φ.coeff_subst_F_congr x.zero_const (-x).zero_const hyp (n := n + 1)
      (fun j m hm => by
        change PowerSeries.coeff m (PowerSeries.mk fun r => negCoeff x r j) =
          PowerSeries.coeff m (y_prev j)
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_left_iff.mpr (fun h => absurd hm h)]) i
    have hyprev_n : PowerSeries.coeff (n + 1) (y_prev i) = 0 := by simp [y_prev]
    rw [hyprev_n, sub_zero] at hcongr
    have hneg_n : PowerSeries.coeff (n + 1) ((-x).val i) =
        -(PowerSeries.coeff (n + 1) (MvPowerSeries.subst (Sum.elim x.val y_prev) (Φ.F i))) := by
      change PowerSeries.coeff (n + 1) (PowerSeries.mk fun r => negCoeff x r i) = _
      rw [PowerSeries.coeff_mk]
      exact negCoeff_succ x n i
    rw [hneg_n] at hcongr
    linear_combination hcongr

noncomputable instance instAddCommGroup : AddCommGroup (FormalPointsR Φ) where
  add_assoc := add_assoc_R
  zero_add := zero_add_R
  add_zero := add_zero_R
  add_comm := add_comm_R
  neg_add_cancel x := by rw [add_comm_R, add_neg_cancel_R]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Over `k = 𝔽_q`, raising every coordinate to the `q`-th power is an injective group
endomorphism `F : 𝒫(R) →+ 𝒫(R)`. -/
noncomputable def frobR [Fintype k] (Φ : FormalGroupLaw k (Fin g)) :
    FormalPointsR Φ →+ FormalPointsR Φ where
  toFun x := ⟨fun i => x.val i ^ Fintype.card k, fun i => by
    rw [map_pow, x.zero_const i, zero_pow Fintype.card_ne_zero]⟩
  map_zero' := by
    apply FormalPointsR.ext; intro i
    simp [zero_pow Fintype.card_ne_zero]
  map_add' x y := by
    apply FormalPointsR.ext; intro i
    have hxy := hasSubst_pair x y
    have hexp : ∀ f : PowerSeries k, f ^ Fintype.card k =
        PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero f :=
      fun f => (FiniteField.PowerSeries.expand_card f).symm
    have hxyq : MvPowerSeries.HasSubst (fun s : Fin g ⊕ Fin g =>
        PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (Sum.elim x.val y.val s)) :=
      FormalGroupLaw.hasSubst_ps fun s => by
        rw [← hexp, map_pow]
        cases s with
        | inl j => rw [Sum.elim_inl, x.zero_const j, zero_pow Fintype.card_ne_zero]
        | inr j => rw [Sum.elim_inr, y.zero_const j, zero_pow Fintype.card_ne_zero]
    change (MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i)) ^ Fintype.card k =
      MvPowerSeries.subst (Sum.elim (fun j => x.val j ^ Fintype.card k)
        (fun j => y.val j ^ Fintype.card k)) (Φ.F i)
    rw [hexp]
    rw [show Sum.elim (fun j => x.val j ^ Fintype.card k) (fun j => y.val j ^ Fintype.card k) =
        fun s => PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (Sum.elim x.val y.val s) by
      funext s; cases s <;> simp [hexp]]
    apply PowerSeries.ext
    intro n
    have hlhs : PowerSeries.coeff n (PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero
        (MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i))) =
        if Fintype.card k ∣ n then
          PowerSeries.coeff (n / Fintype.card k) (MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i))
        else 0 := by
      split_ifs with hdvd
      · obtain ⟨m, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left m Fintype.card_pos, PowerSeries.coeff_expand_mul]
      · exact PowerSeries.coeff_expand_of_not_dvd _ _ _ hdvd
    rw [hlhs]
    have hrhs : PowerSeries.coeff n (MvPowerSeries.subst
        (fun s => PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (Sum.elim x.val y.val s))
        (Φ.F i)) =
        ∑ᶠ e : Fin g ⊕ Fin g →₀ ℕ, MvPowerSeries.coeff e (Φ.F i) *
          PowerSeries.coeff n (e.prod fun s m =>
            PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (Sum.elim x.val y.val s) ^ m) := by
      simpa [PowerSeries.coeff, smul_eq_mul] using
        MvPowerSeries.coeff_subst hxyq (Φ.F i) (Finsupp.single () n)
    rw [hrhs]
    have hprod_eq : ∀ e : Fin g ⊕ Fin g →₀ ℕ,
        (e.prod fun s m =>
          PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (Sum.elim x.val y.val s) ^ m) =
        PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero
          (e.prod fun s m => Sum.elim x.val y.val s ^ m) := fun e => by
      rw [map_finsuppProd]
      exact Finsupp.prod_congr fun s _ => (map_pow _ _ _).symm
    simp_rw [hprod_eq]
    split_ifs with hdvd
    · obtain ⟨m, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left m Fintype.card_pos]
      have hsubm : PowerSeries.coeff m (MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i)) =
          ∑ᶠ e : Fin g ⊕ Fin g →₀ ℕ, MvPowerSeries.coeff e (Φ.F i) *
            PowerSeries.coeff m (e.prod fun s r => Sum.elim x.val y.val s ^ r) := by
        simpa [PowerSeries.coeff, smul_eq_mul] using
          MvPowerSeries.coeff_subst hxy (Φ.F i) (Finsupp.single () m)
      rw [hsubm]
      exact finsum_congr fun e => by rw [PowerSeries.coeff_expand_mul]
    · symm
      exact finsum_eq_zero_of_forall_eq_zero fun e => by
        rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hdvd, mul_zero]

theorem frobR_injective [Fintype k] (Φ : FormalGroupLaw k (Fin g)) :
    Function.Injective (frobR Φ) := by
  intro x y hxy
  apply FormalPointsR.ext
  intro i
  apply PowerSeries.ext
  intro d
  have h := congrArg (fun z : FormalPointsR Φ =>
    PowerSeries.coeff (Fintype.card k * d) (z.val i)) hxy
  change PowerSeries.coeff (Fintype.card k * d) (x.val i ^ Fintype.card k) =
    PowerSeries.coeff (Fintype.card k * d) (y.val i ^ Fintype.card k) at h
  rw [← FiniteField.PowerSeries.expand_card, ← FiniteField.PowerSeries.expand_card,
    PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at h
  exact h

end FormalPointsR

/-! ## Direct limit `𝒫(R_∞) = ⋃_{n ≥ 0} F^{-n} 𝒫(R)` -/

section DirectLimit

variable [Fintype k] (Φ : FormalGroupLaw k (Fin g))

/-- Equivalence relation on `ℕ × 𝒫(R)`: `(n, z) ~ (m, w)` means `F^{-n} z = F^{-m} w`,
i.e., `F^m z = F^n w`. -/
def frobRel (a b : ℕ × FormalPointsR Φ) : Prop :=
  (⇑(FormalPointsR.frobR Φ))^[b.1] a.2 = (⇑(FormalPointsR.frobR Φ))^[a.1] b.2

lemma frobRel_equiv : Equivalence (frobRel Φ) where
  refl _ := rfl
  symm h := h.symm
  trans {a b c} hab hbc := by
    unfold frobRel at hab hbc ⊢
    have hinj : Function.Injective ((⇑(FormalPointsR.frobR Φ))^[b.1]) :=
      (FormalPointsR.frobR_injective Φ).iterate b.1
    apply hinj
    calc (⇑(FormalPointsR.frobR Φ))^[b.1] ((⇑(FormalPointsR.frobR Φ))^[c.1] a.2)
        = (⇑(FormalPointsR.frobR Φ))^[c.1] ((⇑(FormalPointsR.frobR Φ))^[b.1] a.2) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
      _ = (⇑(FormalPointsR.frobR Φ))^[c.1] ((⇑(FormalPointsR.frobR Φ))^[a.1] b.2) := by rw [hab]
      _ = (⇑(FormalPointsR.frobR Φ))^[a.1] ((⇑(FormalPointsR.frobR Φ))^[c.1] b.2) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
      _ = (⇑(FormalPointsR.frobR Φ))^[a.1] ((⇑(FormalPointsR.frobR Φ))^[b.1] c.2) := by rw [hbc]
      _ = (⇑(FormalPointsR.frobR Φ))^[b.1] ((⇑(FormalPointsR.frobR Φ))^[a.1] c.2) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

def frobSetoid : Setoid (ℕ × FormalPointsR Φ) :=
  ⟨frobRel Φ, frobRel_equiv Φ⟩

/-- Concrete group of formal points `𝒫(R_∞) = ⋃_{n ≥ 0} F^{-n} 𝒫(R)`. -/
def FormalPointsInf : Type := Quotient (frobSetoid Φ)

namespace FormalPointsInf

variable {Φ}

/-- Representative `F^{-n} z` in `𝒫(R_∞)`. -/
def mk (n : ℕ) (z : FormalPointsR Φ) : FormalPointsInf Φ :=
  Quotient.mk (frobSetoid Φ) (n, z)

lemma mk_eq_iff {n m : ℕ} {z w : FormalPointsR Φ} :
    mk n z = mk m w ↔ (⇑(FormalPointsR.frobR Φ))^[m] z = (⇑(FormalPointsR.frobR Φ))^[n] w :=
  Quotient.eq (r := frobSetoid Φ)

private lemma frobR_iter_add (n : ℕ) (x y : FormalPointsR Φ) :
    (⇑(FormalPointsR.frobR Φ))^[n] (x + y) =
      (⇑(FormalPointsR.frobR Φ))^[n] x + (⇑(FormalPointsR.frobR Φ))^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma frobR_iter_zero (n : ℕ) :
    (⇑(FormalPointsR.frobR Φ))^[n] (0 : FormalPointsR Φ) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma frobR_iter_neg (n : ℕ) (x : FormalPointsR Φ) :
    (⇑(FormalPointsR.frobR Φ))^[n] (-x) = -((⇑(FormalPointsR.frobR Φ))^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_neg]

instance : Zero (FormalPointsInf Φ) := ⟨mk 0 0⟩

noncomputable instance : Add (FormalPointsInf Φ) where
  add := Quotient.lift₂
    (fun a b => mk (a.1 + b.1) ((⇑(FormalPointsR.frobR Φ))^[b.1] a.2 +
      (⇑(FormalPointsR.frobR Φ))^[a.1] b.2))
    (by
      rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ ⟨m₁, y₁⟩ ⟨m₂, y₂⟩ h1 h2
      change (⇑(FormalPointsR.frobR Φ))^[m₁] x₁ = (⇑(FormalPointsR.frobR Φ))^[n₁] y₁ at h1
      change (⇑(FormalPointsR.frobR Φ))^[m₂] x₂ = (⇑(FormalPointsR.frobR Φ))^[n₂] y₂ at h2
      rw [mk_eq_iff, frobR_iter_add, frobR_iter_add]
      congr 1
      · calc (⇑(FormalPointsR.frobR Φ))^[m₁ + m₂] ((⇑(FormalPointsR.frobR Φ))^[n₂] x₁)
            = (⇑(FormalPointsR.frobR Φ))^[m₂ + n₂] ((⇑(FormalPointsR.frobR Φ))^[m₁] x₁) := by
              rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega
          _ = (⇑(FormalPointsR.frobR Φ))^[m₂ + n₂] ((⇑(FormalPointsR.frobR Φ))^[n₁] y₁) := by rw [h1]
          _ = (⇑(FormalPointsR.frobR Φ))^[n₁ + n₂] ((⇑(FormalPointsR.frobR Φ))^[m₂] y₁) := by
              rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega
      · calc (⇑(FormalPointsR.frobR Φ))^[m₁ + m₂] ((⇑(FormalPointsR.frobR Φ))^[n₁] x₂)
            = (⇑(FormalPointsR.frobR Φ))^[m₁ + n₁] ((⇑(FormalPointsR.frobR Φ))^[m₂] x₂) := by
              rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega
          _ = (⇑(FormalPointsR.frobR Φ))^[m₁ + n₁] ((⇑(FormalPointsR.frobR Φ))^[n₂] y₂) := by rw [h2]
          _ = (⇑(FormalPointsR.frobR Φ))^[n₁ + n₂] ((⇑(FormalPointsR.frobR Φ))^[m₁] y₂) := by
              rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega)

noncomputable instance : Neg (FormalPointsInf Φ) where
  neg := Quotient.lift (fun a => mk a.1 (-a.2)) (by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    change (⇑(FormalPointsR.frobR Φ))^[m] x = (⇑(FormalPointsR.frobR Φ))^[n] y at h
    rw [mk_eq_iff, frobR_iter_neg, frobR_iter_neg, h])

lemma mk_add (n m : ℕ) (x y : FormalPointsR Φ) :
    mk n x + mk m y =
      mk (n + m) ((⇑(FormalPointsR.frobR Φ))^[m] x + (⇑(FormalPointsR.frobR Φ))^[n] y) := rfl

lemma mk_neg (n : ℕ) (x : FormalPointsR Φ) : -(mk n x) = mk n (-x) := rfl

noncomputable instance instAddCommGroup : AddCommGroup (FormalPointsInf Φ) where
  add_assoc a b c := by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    induction c using Quotient.ind with | _ c =>
    rcases a with ⟨n₁, x₁⟩; rcases b with ⟨n₂, x₂⟩; rcases c with ⟨n₃, x₃⟩
    change mk _ _ = mk _ _
    rw [mk_eq_iff]
    simp only [frobR_iter_add, ← Function.iterate_add_apply]
    rw [add_assoc]
    congr 1
    · congr 1; omega
    · congr 1
      · congr 1; omega
      · congr 1; omega
  zero_add a := by
    induction a using Quotient.ind with | _ a =>
    rcases a with ⟨n, x⟩
    change mk (0 + n) _ = mk n x
    rw [mk_eq_iff]
    simp
  add_zero a := by
    induction a using Quotient.ind with | _ a =>
    rcases a with ⟨n, x⟩
    change mk (n + 0) _ = mk n x
    rw [mk_eq_iff]
    simp
  add_comm a b := by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    rcases a with ⟨n, x⟩; rcases b with ⟨m, y⟩
    change mk _ _ = mk _ _
    rw [mk_eq_iff, add_comm n m, add_comm ((⇑(FormalPointsR.frobR Φ))^[m] x)]
  neg_add_cancel a := by
    induction a using Quotient.ind with | _ a =>
    rcases a with ⟨n, x⟩
    change mk (n + n) _ = mk 0 0
    rw [mk_eq_iff]
    simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Canonical embedding `𝒫(R) ↪ 𝒫(R_∞)`. -/
noncomputable def ofR : FormalPointsR Φ →+ FormalPointsInf Φ where
  toFun z := mk 0 z
  map_zero' := rfl
  map_add' x y := by
    change mk 0 (x + y) = mk (0 + 0) _
    simp

theorem ofR_injective : Function.Injective (ofR (Φ := Φ)) := by
  intro x y h
  change mk 0 x = mk 0 y at h
  exact mk_eq_iff.mp h

/-- The Frobenius automorphism `F : 𝒫(R_∞) ≃+ 𝒫(R_∞)`. -/
noncomputable def frobInf : FormalPointsInf Φ ≃+ FormalPointsInf Φ where
  toFun := Quotient.lift (fun a => mk a.1 (FormalPointsR.frobR Φ a.2)) (by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    change (⇑(FormalPointsR.frobR Φ))^[m] x = (⇑(FormalPointsR.frobR Φ))^[n] y at h
    rw [mk_eq_iff, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
      ← Function.iterate_succ_apply, Function.iterate_succ_apply', h])
  invFun := Quotient.lift (fun a => mk (a.1 + 1) a.2) (by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    change (⇑(FormalPointsR.frobR Φ))^[m] x = (⇑(FormalPointsR.frobR Φ))^[n] y at h
    rw [mk_eq_iff, Function.iterate_succ_apply', Function.iterate_succ_apply', h])
  left_inv a := by
    induction a using Quotient.ind with | _ a =>
    rcases a with ⟨n, x⟩
    change mk (n + 1) (FormalPointsR.frobR Φ x) = mk n x
    rw [mk_eq_iff, Function.iterate_succ_apply]
  right_inv a := by
    induction a using Quotient.ind with | _ a =>
    rcases a with ⟨n, x⟩
    change mk (n + 1) (FormalPointsR.frobR Φ x) = mk n x
    rw [mk_eq_iff, Function.iterate_succ_apply]
  map_add' a b := by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    rcases a with ⟨n, x⟩; rcases b with ⟨m, y⟩
    change mk (n + m) (FormalPointsR.frobR Φ _) = mk (n + m) _
    rw [map_add, ← Function.iterate_succ_apply' (⇑(FormalPointsR.frobR Φ)),
      Function.iterate_succ_apply (⇑(FormalPointsR.frobR Φ)),
      ← Function.iterate_succ_apply' (⇑(FormalPointsR.frobR Φ)),
      Function.iterate_succ_apply (⇑(FormalPointsR.frobR Φ))]

lemma frobInf_mk (n : ℕ) (z : FormalPointsR Φ) :
    frobInf (mk n z) = mk n (FormalPointsR.frobR Φ z) := rfl

lemma frobInf_iter_mk (m n : ℕ) (z : FormalPointsR Φ) :
    (⇑(frobInf (Φ := Φ)))^[m] (mk n z) = mk n ((⇑(FormalPointsR.frobR Φ))^[m] z) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, frobInf_mk, Function.iterate_succ_apply']

lemma frobInf_ofR (z : FormalPointsR Φ) : frobInf (ofR z) = ofR (FormalPointsR.frobR Φ z) := rfl

lemma frobInf_pow_mem_range (x : FormalPointsInf Φ) :
    ∃ n : ℕ, (⇑(frobInf (Φ := Φ)))^[n] x ∈ ofR.range := by
  induction x using Quotient.ind with | _ a =>
  rcases a with ⟨n, z⟩
  refine ⟨n, z, ?_⟩
  change mk 0 z = (⇑(frobInf (Φ := Φ)))^[n] (mk n z)
  rw [frobInf_iter_mk, mk_eq_iff, Function.iterate_zero_apply]

/-- Coordinates of a formal point in `𝒫(R) ⊆ 𝒫(R_∞)` (and `0` outside `𝒫(R)`). -/
noncomputable def coord (x : FormalPointsInf Φ) : Fin g → PowerSeries k :=
  open Classical in
  if h : x ∈ ofR.range then h.choose.val else 0

lemma coord_ofR (z : FormalPointsR Φ) : coord (ofR z) = z.val := by
  classical
  have h : ofR z ∈ ofR.range := ⟨z, rfl⟩
  simp only [coord, h, ↓reduceDIte]
  have heq : h.choose = z := ofR_injective h.choose_spec
  rw [heq]

lemma coord_zero : coord (0 : FormalPointsInf Φ) = 0 := by
  have h0 : (0 : FormalPointsInf Φ) = ofR 0 := rfl
  rw [h0, coord_ofR]
  rfl

/-- Level-`n` coordinates of `x ∈ 𝒫(R_n)`: simply `coord (F^n x)`! -/
noncomputable def levCoord (n : ℕ) (x : FormalPointsInf Φ) : Fin g → PowerSeries k :=
  coord ((⇑(frobInf (Φ := Φ)))^[n] x)

lemma levCoord_zero (x : FormalPointsInf Φ) : levCoord 0 x = coord x := rfl

lemma levCoord_succ (n : ℕ) (x : FormalPointsInf Φ) (hx : (⇑(frobInf (Φ := Φ)))^[n] x ∈ ofR.range) :
    levCoord (n + 1) x =
      fun i => PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (levCoord n x i) := by
  obtain ⟨z, hz⟩ := hx
  unfold levCoord
  rw [Function.iterate_succ_apply', ← hz, frobInf_ofR, coord_ofR, coord_ofR]
  funext i
  exact (FiniteField.PowerSeries.expand_card (z.val i)).symm

lemma levCoord_frob (n : ℕ) (x : FormalPointsInf Φ) (hx : (⇑(frobInf (Φ := Φ)))^[n] x ∈ ofR.range) :
    levCoord n (frobInf x) = fun i => levCoord n x i ^ Fintype.card k := by
  obtain ⟨z, hz⟩ := hx
  unfold levCoord
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', ← hz, frobInf_ofR,
    coord_ofR, coord_ofR]
  rfl

end FormalPointsInf

end DirectLimit

end FormalPoints

end OrdinaryML.Honest
