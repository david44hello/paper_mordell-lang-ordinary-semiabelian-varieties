-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.World

/-!
# A Frobenius polynomial is good (§3.1)

A monic `P ∈ ℤ[T]` whose complex roots all have absolute value `q` or `√q`, `q ≥ 2`, is good:
`0` is not a root (so `P(0) ≠ 0`) and no root has absolute value `1`.
-/

open Polynomial

namespace OrdinaryML

public theorem isGoodPoly_of_roots (P : ℤ[X]) (q : ℕ) (hq : 2 ≤ q) (hP : P.Monic)
    (hroots : ∀ ζ : ℂ, aeval ζ P = 0 → ‖ζ‖ = (q : ℝ) ∨ ‖ζ‖ ^ 2 = (q : ℝ)) : IsGoodPoly P := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨hP, ?_, ?_⟩
  · intro h0
    have hroot : aeval (0 : ℂ) P = 0 := by
      rw [aeval_def, eval₂_at_zero, h0, map_zero]
    rcases hroots 0 hroot with h | h <;> simp at h <;> linarith
  · intro ζ hζ n hn hpow
    have h1 : ‖ζ‖ = 1 := by
      have : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (Nat.pos_iff_ne_zero.1 hn)).1 this
    rcases hroots ζ hζ with h | h <;> rw [h1] at h <;> norm_num at h <;> linarith

end OrdinaryML
