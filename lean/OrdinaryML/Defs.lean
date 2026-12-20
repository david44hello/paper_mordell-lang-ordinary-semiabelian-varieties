-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Definitions

Shared definitions for the Lean statements of the paper
*Full Mordell–Lang for ordinary semiabelian varieties in positive characteristic*.

* A series `H(t, Z) = ∑_i t^i H_i(Z)` in `k[[t, Z]]` is given by its coefficient series
  `H : ℕ → MvPowerSeries σ k`, `H i = H_i(Z)`, with `σ` indexing the tuple `Z`.
  `evalAt u H z` is the value `H(u, z) = ∑_i u^i H_i(z)` in `k[[t]]` for a tuple `z` of series
  with zero constant term (so that `H_i(z)` is `MvPowerSeries.subst z (H i)`) and `u` with zero
  constant term. Since `u^i` then has order at least `i`, only `i ≤ d` contribute to the
  coefficient of `t^d`. In particular `evalAt PowerSeries.X H z` is `H(t, z)`.
* `companionD b` is the integer matrix of the endomorphism
  `D(z_0, …, z_{l-1}) = (z_1, …, z_{l-1}, -∑_{i<l} [b_i] z_i)` of `G^l` in Lemma 5.2, for `l = n + 1`.
-/

@[expose] public section

namespace OrdinaryML

/-- The value `H(u, z) = ∑_i u^i H_i(z)` of the series `H(t, Z) = ∑_i t^i H_i(Z)` (Lemma 2.1),
given by its coefficients: the coefficient of `t^d` is `∑_{i ≤ d} [t^d] (u^i H_i(z))`. For `u`
with zero constant term the terms with `i > d` vanish, so this is the full sum. -/
noncomputable def evalAt {k σ : Type*} [CommRing k] (u : PowerSeries k)
    (H : ℕ → MvPowerSeries σ k) (z : σ → PowerSeries k) : PowerSeries k :=
  PowerSeries.mk fun d => ∑ i ∈ Finset.range (d + 1),
    PowerSeries.coeff d (u ^ i * MvPowerSeries.subst z (H i))

/-- The integer matrix of `D(z_0, …, z_{l-1}) = (z_1, …, z_{l-1}, -∑_{i<l} [b_i] z_i)`
(Lemma 5.2) for `l = n + 1`: row `i < n` is the unit row `e_{i+1}`, and the last row is `-b`. -/
def companionD {n : ℕ} (b : Fin (n + 1) → ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j => if (i : ℕ) < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else -b j

end OrdinaryML
