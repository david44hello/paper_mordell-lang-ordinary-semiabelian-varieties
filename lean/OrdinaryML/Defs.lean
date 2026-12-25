-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.NoetherianSpace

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

/-! ## §3 The local setup of Theorem B

Lean's library has no semiabelian schemes and no formal groups in several variables, so the
setup of §3 is recorded as structures whose fields are the standard facts the paper uses.
`k = 𝔽_q` carries the discrete topology, so the product topology on `k[[t]]` (coefficientwise,
`PowerSeries.WithPiTopology`) is the `t`-adic topology. -/

open scoped PowerSeries.WithPiTopology in
/-- §3. The formal points of `𝒢/R`, `R = k[[t]]`, `k = 𝔽_q`, whose formal completion is constant
(the model `(10)`, with group law over `k`), with their coordinates.

* `FP` is the group `𝒫(R_∞)` of points reducing to the identity, a `ℤ_p`-module [Z §5.1, p. 123],
  embedded in the points `Pt` of the generic fibre by `emb`. `PR` is `𝒫(R)`.
* `frob` is the Frobenius `F`, an automorphism of `𝒫(R_∞)` with `F 𝒫(R) ⊆ 𝒫(R)` and
  `𝒫(R_∞) = ⋃_n F^{-n} 𝒫(R)`.
* `coord x` is the coordinate tuple, in `t k[[t]]`, of `x ∈ 𝒫(R)` in `g` formal parameters of
  the constant model. Coordinates determine the point. The group law is given by the series
  `law` over `k`, `F` raises coordinates to the `q`-th power, and `a ↦ a • x` is continuous on
  `ℤ_p` for the `t`-adic topology (§3.1; [Z §5.1, p. 123]). -/
structure FormalData (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] (Pt : Type) [AddCommGroup Pt] where
  /-- `g = dim G`, the number of formal parameters. -/
  g : ℕ
  /-- The group `𝒫(R_∞)` of points reducing to the identity. -/
  FP : Type
  [instAddCommGroupFP : AddCommGroup FP]
  [instModuleFP : Module ℤ_[p] FP]
  /-- `𝒫(R_∞) ⊆ G(K_∞) ⊆ G(K̄)`. -/
  emb : FP →+ Pt
  emb_injective : Function.Injective emb
  /-- The group `𝒫(R)`. -/
  PR : Submodule ℤ_[p] FP
  /-- The Frobenius `F`, raising formal coordinates to the `q`-th power. -/
  frob : FP ≃+ FP
  frob_mem : ∀ x ∈ PR, frob x ∈ PR
  exists_frob_pow_mem : ∀ x : FP, ∃ n : ℕ, (⇑frob)^[n] x ∈ PR
  /-- Formal coordinates of points of `𝒫(R)` (values outside `𝒫(R)` are irrelevant). -/
  coord : FP → Fin g → PowerSeries k
  constantCoeff_coord : ∀ x ∈ PR, ∀ i, PowerSeries.constantCoeff (coord x i) = 0
  coord_injOn : Set.InjOn coord PR
  coord_zero : coord 0 = 0
  /-- The formal group law of the constant model, over `k`. -/
  law : Fin g → MvPowerSeries (Fin g ⊕ Fin g) k
  coord_add : ∀ x ∈ PR, ∀ y ∈ PR,
    coord (x + y) = fun i => MvPowerSeries.subst (Sum.elim (coord x) (coord y)) (law i)
  coord_frob : ∀ x ∈ PR, coord (frob x) = fun i => coord x i ^ Fintype.card k
  continuous_coord_smul : ∀ x ∈ PR, Continuous fun a : ℤ_[p] => coord (a • x)

attribute [instance] FormalData.instAddCommGroupFP FormalData.instModuleFP

/-- §3. The local setup of Theorem B: the formal points of `𝒢/R` (`FormalData`) inside the points
`Pt = G(K̄)` with the Zariski topology (its closed sets are the `K̄`-points of the closed
subvarieties of `G_{K̄}`; it is noetherian and translations are continuous), together with the
standard inputs of §3, *Equations*. The two consequences used in the proof
(`exists_levelClosed_trace`, `equations_of_levelClosed`) are theorems, not fields.

* `ClosedInf`: the closed subvarieties defined over the perfect field `K_∞ = ⋃_a K_a`, and
  `LevelClosed a` those defined over `K_a = k((t^{1/q^a}))`.
* `levCoord n x`: for `x ∈ 𝒫(R_n)` (`R_n = k[[t^{1/q^n}]]`, i.e. `F^n x ∈ 𝒫(R)`), the coordinates
  of `x`, as series in the uniformizer `s = t^{1/q^n}` of `R_n`. -/
structure LocalModel (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] (Pt : Type) [AddCommGroup Pt]
    [TopologicalSpace Pt] extends FormalData p k Pt where
  noetherianSpace : TopologicalSpace.NoetherianSpace Pt
  continuous_add_left : ∀ a : Pt, Continuous (a + ·)
  /-- Closed subvarieties of `G_{K̄}` defined over `K_∞`. -/
  ClosedInf : Set (Set Pt)
  /-- [standard: Galois descent — the Zariski closure of a set of `K_∞`-points is defined over the
  perfect field `K_∞`; §3, Equations] -/
  closure_mem_closedInf : ∀ T : Set FP, closure (emb '' T) ∈ ClosedInf
  /-- Closed subvarieties of `G_{K̄}` defined over the level `K_a = k((t^{1/q^a}))`. -/
  LevelClosed : ℕ → Set (Set Pt)
  /-- [standard: finitely many equations have finitely many coefficients, and `K_∞ = ⋃_a K_a`] -/
  exists_level : ∀ Y ∈ ClosedInf, ∃ a : ℕ, Y ∈ LevelClosed a
  /-- The coordinates of a point of `𝒫(R_n)` in the uniformizer `s = t^{1/q^n}` of `R_n`. -/
  levCoord : ℕ → FP → Fin g → PowerSeries k
  /-- [standard] At level `0` these are the coordinates `coord`. -/
  levCoord_zero : ∀ x ∈ PR, levCoord 0 x = coord x
  /-- [standard: `R_n ⊆ R_{n+1}` with `t^{1/q^n} = (t^{1/q^{n+1}})^q`] A point of `𝒫(R_n)` has, at
  level `n + 1`, the coordinates expanded by `s ↦ s^q`. -/
  levCoord_succ : ∀ (n : ℕ) (x : FP), (⇑frob)^[n] x ∈ PR →
    levCoord (n + 1) x = fun i => PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (levCoord n x i)
  /-- [standard: `F` raises the coordinates of the constant model to the `q`-th power, at every
  level] -/
  levCoord_frob : ∀ (n : ℕ) (x : FP), (⇑frob)^[n] x ∈ PR →
    levCoord n (frob x) = fun i => levCoord n x i ^ Fintype.card k
  /-- [standard: expansion; §3, Equations] For `Y` defined over the level `a`: on an affine
  neighbourhood of the identity section over `R_a` clear denominators in finitely many equations
  `f_r` of `Y` and expand them in the formal coordinates, `f_r = H_r(u, Z) = ∑ u^i H_{r,i}(Z)` over
  `k`, `u = t^{1/q^a}`. Then `f_r(x) = H_r(u, z(x))` for every `x ∈ 𝒫(R_∞)`, read in `R_n = k[[s]]`
  for one level `n ≥ a` with `x ∈ 𝒫(R_n)`, where `u = s^{q^{n-a}}`. (The test at every later level
  is then a theorem, `equations_of_levelClosed`, by transport of coefficients.) -/
  expansion : ∀ (a : ℕ) (Y : Set Pt), Y ∈ LevelClosed a →
    ∃ (l : ℕ) (H : Fin l → ℕ → MvPowerSeries (Fin g) k),
      ∀ x : FP, ∃ n : ℕ, a ≤ n ∧ (⇑frob)^[n] x ∈ PR ∧
        (emb x ∈ Y ↔ ∀ r, evalAt (PowerSeries.X ^ (Fintype.card k ^ (n - a))) (H r)
          (levCoord n x) = 0)

/-- The set `V = ⋃_n F^{-n} M` of (3), for a set `M` of formal points. -/
def LocalModel.V {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt]
    (Λ : LocalModel p k Pt) (M : Set Λ.FP) :
    Set Λ.FP :=
  {x | ∃ n : ℕ, (⇑Λ.frob)^[n] x ∈ M}

end OrdinaryML
