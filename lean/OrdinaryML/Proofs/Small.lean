-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Order.Group.Nat

/-!
# Short algebraic steps

Counting torsion (§5), the rank split (§7), the compositum degree (§7.1), the minimal depth
step (§4) and the Frobenius polynomial (§3.1).
-/

@[expose] public section

open Polynomial

namespace OrdinaryML

theorem lemma_7_1_rank_split_proof (r₁ r₂ d₁ d₂ : ℕ) (h₁ : r₁ ≤ d₁) (h₂ : r₂ ≤ d₂)
    (h : r₁ + r₂ = d₁ + d₂) : r₁ = d₁ ∧ r₂ = d₂ := by
  omega

/-- For ℓ ≥ 2, if `ℓ^{mB} ≤ c ℓ^{ma}` for every `m` and `a < B`, taking `m = c` gives
`c < 2^c ≤ ℓ^{c(B - a)} ≤ c`. -/
private theorem exponent_eq (ℓ a B c : ℕ) (hℓ : 2 ≤ ℓ) (hle : a ≤ B)
    (hcount : ∀ m : ℕ, ℓ ^ (m * B) ≤ c * ℓ ^ (m * a)) : a = B := by
  by_contra hne
  have hlt : 1 ≤ B - a := by omega
  have hsplit : ℓ ^ (c * B) = ℓ ^ (c * a) * ℓ ^ (c * (B - a)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hle]
  have hpos : 0 < ℓ ^ (c * a) := by positivity
  have hupper : ℓ ^ (c * (B - a)) ≤ c := by
    have h := hcount c
    rw [hsplit] at h
    exact le_of_mul_le_mul_left (h.trans_eq (mul_comm _ _)) hpos
  have hlower : c < ℓ ^ (c * (B - a)) :=
    calc c < 2 ^ c := Nat.lt_two_pow_self
      _ ≤ ℓ ^ c := Nat.pow_le_pow_left hℓ c
      _ ≤ ℓ ^ (c * (B - a)) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right c (by omega))
  omega

theorem sec5_1_torsion_count_proof (ℓ t g t' g' c : ℕ) (hℓ : 2 ≤ ℓ) (ht : t' ≤ t) (hg : g' ≤ g)
    (hcount : ∀ m : ℕ, ℓ ^ (m * (t + 2 * g)) ≤ c * ℓ ^ (m * (t' + 2 * g'))) :
    t' = t ∧ g' = g := by
  have heq := exponent_eq ℓ (t' + 2 * g') (t + 2 * g) c hℓ (by omega) hcount
  omega

theorem sec7_1_compositum_degree_proof {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E₁ E₂ : IntermediateField K L) [FiniteDimensional K E₁] [FiniteDimensional K E₂] (b : ℕ)
    (h₁ : Module.finrank K E₁ ≤ b) (h₂ : Module.finrank K E₂ ≤ b) :
    Module.finrank K ↥(E₁ ⊔ E₂) ≤ b ^ 2 ∧ b ^ 2 < b ^ 2 + 1 := by
  refine ⟨?_, Nat.lt_succ_self _⟩
  calc Module.finrank K ↥(E₁ ⊔ E₂) ≤ Module.finrank K E₁ * Module.finrank K E₂ :=
        IntermediateField.finrank_sup_le E₁ E₂
    _ ≤ b * b := Nat.mul_le_mul h₁ h₂
    _ = b ^ 2 := (sq b).symm

/-! ### §4 minimal depth -/

private theorem iter_sub {P : Type*} [AddCommGroup P] (F : P ≃+ P) (n : ℕ) (a b : P) :
    (⇑F)^[n] (a - b) = (⇑F)^[n] a - (⇑F)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

private theorem iter_symm {P : Type*} [AddCommGroup P] (F : P ≃+ P) (n : ℕ) (y : P) :
    (⇑F)^[n] ((⇑F.symm)^[n] y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', AddEquiv.apply_symm_apply, ih]

private theorem symm_iter_mem {P : Type*} [AddCommGroup P] (F : P ≃+ P) (S : AddSubgroup P)
    (hS : ∀ s, s ∈ S ↔ F s ∈ S) (n : ℕ) (y : P) (hy : y ∈ S) : (⇑F.symm)^[n] y ∈ S := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hS _).mpr (by rwa [AddEquiv.apply_symm_apply])

theorem sec4_minimal_depth_proof {P : Type*} [AddCommGroup P] (F : P ≃+ P) (M S : AddSubgroup P)
    (hS : ∀ s, s ∈ S ↔ F s ∈ S) (x s : P) (hs : s ∈ S) (n : ℕ) (hn : 0 < n)
    (hxs : (⇑F)^[n] (x - s) ∈ M) (hmin : ∀ n' < n, ∀ s' ∈ S, (⇑F)^[n'] (x - s') ∉ M) :
    ∀ v ∈ M, ∀ s' ∈ S, (⇑F)^[n] (x - s) ≠ F v + s' := by
  intro v hv s' hs' heq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set s'' := s + (⇑F.symm)^[m + 1] s' with hs''def
  have hs'' : s'' ∈ S := S.add_mem hs (symm_iter_mem F S hS (m + 1) s' hs')
  have hshift : (⇑F)^[m + 1] (x - s'') = F v := by
    have h1 : x - s'' = (x - s) - (⇑F.symm)^[m + 1] s' := by rw [hs''def]; abel
    rw [h1, iter_sub, heq, iter_symm]
    abel
  have hv' : (⇑F)^[m] (x - s'') = v := by
    rw [Function.iterate_succ_apply'] at hshift
    exact F.injective hshift
  exact hmin m (Nat.lt_succ_self m) s'' hs'' (hv' ▸ hv)

/-! ### §3.1 the Frobenius polynomial -/

private theorem aeval_zero_eq (P : ℤ[X]) : aeval (0 : ℂ) P = ((P.coeff 0 : ℤ) : ℂ) := by
  simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero]

theorem sec3_1_frobenius_polynomial_proof (q l : ℕ) (hq : 2 ≤ q) (hl : 1 ≤ l) (P₁ : ℤ[X])
    (hP₁ : P₁.Monic) (hroots : ∀ z : ℂ, aeval z P₁ = 0 → ‖z‖ ^ 2 = q) :
    (P₁ * (X ^ l - C ((q : ℤ) ^ l))).Monic ∧ (P₁ * (X ^ l - C ((q : ℤ) ^ l))).coeff 0 ≠ 0 ∧
      ∀ ζ : ℂ, (∃ r : ℕ, 0 < r ∧ ζ ^ r = 1) →
        aeval ζ (P₁ * (X ^ l - C ((q : ℤ) ^ l))) ≠ 0 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : (q : ℝ) ≠ 1 := by exact_mod_cast (show q ≠ 1 by omega)
  refine ⟨hP₁.mul (monic_X_pow_sub_C _ (by omega)), ?_, ?_⟩
  · rw [mul_coeff_zero]
    refine mul_ne_zero ?_ ?_
    · intro h0
      have hz := hroots 0 (by rw [aeval_zero_eq, h0]; simp)
      simp at hz
      exact hq0 hz.symm
    · rw [coeff_sub, coeff_X_pow, coeff_C_zero]
      simp only [show (0 : ℕ) ≠ l by omega, ite_false, zero_sub, neg_ne_zero]
      exact pow_ne_zero _ (by exact_mod_cast (show q ≠ 0 by omega))
  · rintro ζ ⟨r, hr, hζ⟩ hzero
    have hn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ (by omega)
    rw [map_mul, mul_eq_zero] at hzero
    rcases hzero with h | h
    · have := hroots ζ h
      rw [hn] at this
      exact hq1 (by simpa using this.symm)
    · have h' : ζ ^ l = ((q : ℂ)) ^ l := by
        simpa [sub_eq_zero] using h
      have hnorm := congrArg norm h'
      rw [norm_pow, norm_pow, hn, one_pow, Complex.norm_natCast] at hnorm
      have : (q : ℝ) ^ l = 1 := hnorm.symm
      rw [pow_eq_one_iff_of_nonneg (by positivity) (by omega)] at this
      exact hq1 this
