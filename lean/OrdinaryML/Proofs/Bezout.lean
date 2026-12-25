-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

open Polynomial

namespace OrdinaryML

/-- The integral resultant supplies the nonzero integer as well as the two
integral polynomial coefficients. Its nonvanishing is checked over the complex numbers. -/
public theorem lemma_5_2_bezout_proof (P : ℤ[X]) (r : ℕ) (hr : 0 < r)
    (hP : ∀ ζ : ℂ, ζ ^ r = 1 → aeval ζ P ≠ 0) :
    ∃ (A B : ℤ[X]) (n : ℤ), n ≠ 0 ∧ A * P + B * (X ^ r - 1) = C n := by
  let Q : ℤ[X] := X ^ r - 1
  have hdeg : Q.natDegree = r := by
    simpa only [C_1] using (natDegree_X_pow_sub_C (n := r) (r := (1 : ℤ)))
  have hcop : IsCoprime (P.map (algebraMap ℤ ℂ)) (Q.map (algebraMap ℤ ℂ)) := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro ζ
    simp only [coe_aeval_eq_eval, eval_map_algebraMap]
    by_cases h : ζ ^ r = 1
    · exact Or.inl (hP ζ h)
    · right
      simpa [Q, sub_eq_zero] using h
  have hne : P.resultant Q ≠ 0 := by
    have hn := resultant_ne_zero _ _ hcop
    rw [natDegree_map_eq_of_injective (algebraMap ℤ ℂ).injective_int,
      natDegree_map_eq_of_injective (algebraMap ℤ ℂ).injective_int, resultant_map_map] at hn
    exact fun he => hn (by rw [he, map_zero])
  obtain ⟨A, B, _, _, hab⟩ := exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl
    (Or.inr (hdeg.symm ▸ hr.ne'))
  exact ⟨A, B, P.resultant Q, hne, by rw [mul_comm A, mul_comm B]; exact hab⟩

end OrdinaryML
