-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

open Polynomial

namespace OrdinaryML

variable {n : ℕ} (b : Fin (n + 1) → ℤ)

private theorem companion_det :
    (companionD b).det = (-1) ^ (n + 1) * b 0 := by
  have hminor : (companionD b).submatrix (Fin.last n).succAbove Fin.succ = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, companionD, Fin.val_castSucc,
      Fin.val_succ, ite_eq_left i.isLt, Nat.succ.injEq, Matrix.one_apply]
    simp [Fin.ext_iff, eq_comm]
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last n)]
  · rw [hminor, Matrix.det_one, mul_one]
    simp [companionD, pow_succ]
  · intro i _ hi
    have hi' : i.val < n := Fin.lt_last_iff_ne_last.mpr hi
    simp [companionD, hi']
  · simp

/-- The first row of D^i times A reads the i-th row of A. -/
private theorem shift_rows (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i j : Fin (n + 1)) : (companionD b ^ i.val * A) 0 j = A i j := by
  induction i using Fin.induction generalizing A with
  | zero => simp
  | succ i ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, mul_assoc, ih, Matrix.mul_apply,
      Finset.sum_eq_single i.succ]
    · simp [companionD, i.isLt]
    · intro k _ hk
      have h : k.val ≠ i.val + 1 := fun he => hk (Fin.ext he)
      simp [companionD, i.isLt, h]
    · simp

private theorem first_row (j : Fin (n + 1)) :
    (aeval (companionD b) (X ^ (n + 1) +
      ∑ i : Fin (n + 1), C (b i) * X ^ i.val)) 0 j = 0 := by
  have hlast : (companionD b ^ (n + 1)) 0 j = -b j := by
    rw [pow_succ]
    simpa [companionD] using shift_rows b (companionD b) (Fin.last n) j
  have he (i : Fin (n + 1)) : (companionD b ^ i.val) 0 j = if i = j then 1 else 0 := by
    simpa only [mul_one, Matrix.one_apply] using shift_rows b 1 i j
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C, ← Algebra.smul_def,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hlast, he]
  simp


/-- The determinant is the signed constant coefficient. The defining polynomial
annihilates the first row by the shift identity and hence every row by commutation. -/
public theorem lemma_5_2_companion_proof {n : ℕ} (b : Fin (n + 1) → ℤ) :
    (companionD b).det = (-1) ^ (n + 1) * b 0 ∧
      aeval (companionD b) (X ^ (n + 1) + ∑ i : Fin (n + 1), C (b i) * X ^ (i : ℕ)) = 0 := by
  refine ⟨companion_det b, ?_⟩
  let P : ℤ[X] := X ^ (n + 1) + ∑ i : Fin (n + 1), C (b i) * X ^ i.val
  let D := companionD b
  change aeval D P = 0
  ext i j
  have comm : D ^ i.val * aeval D P = aeval D P * D ^ i.val := by
    simpa only [map_mul, map_pow, aeval_X] using
      congrArg (aeval D) (mul_comm (X ^ i.val) P)
  rw [← shift_rows b (aeval D P) i j, comm, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [show aeval D P 0 k = 0 from first_row b k, zero_mul]

end OrdinaryML
