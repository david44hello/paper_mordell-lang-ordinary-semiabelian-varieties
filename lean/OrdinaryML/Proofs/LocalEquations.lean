-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
import OrdinaryML.Proofs.ChartSeries
import OrdinaryML.Proofs.Series

/-!
# §3, Equations

From the standard inputs of `LocalModel` (Galois descent over `K_∞`, finitely many coefficients,
level coordinates, expansion):

* `exists_levelClosed_trace`: the closure `Y` of the trace of a closed `X` on `𝒫(R_∞)` is defined
  over a finite level and has the same trace;
* `levCoord_eq_coord`: the level-`n` coordinates of `x ∈ 𝒫(R_n)` have the same coefficients as
  `coord (F^n x)` (since `a^q = a` on `k = 𝔽_q`);
* `equations_of_levelClosed`: the expanded equations test membership at every later level;
* `equations`: the combined test used in the proof of Theorem B.
-/

namespace OrdinaryML

namespace LocalModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
  [TopologicalSpace k] [DiscreteTopology k] {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt]

/-- §3, Equations: the closure `Y` of the trace of a closed `X` on `𝒫(R_∞)` is defined over a finite
level and has the same trace. -/
public theorem exists_levelClosed_trace (Λ : LocalModel p k Pt) :
    ∀ X : Set Pt, IsClosed X →
      ∃ (a : ℕ) (Y : Set Pt), Y ∈ Λ.LevelClosed a ∧ ∀ x : Λ.FP, Λ.emb x ∈ Y ↔ Λ.emb x ∈ X := by
  intro X hX
  obtain ⟨a, ha⟩ := Λ.exists_level _ (Λ.closure_mem_closedInf (Λ.emb ⁻¹' X))
  refine ⟨a, _, ha, fun x => ⟨fun hx => ?_, fun hx => subset_closure ⟨x, hx, rfl⟩⟩⟩
  exact closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact hy) hX hx

/-- §3: the level-`n` coordinates of `x ∈ 𝒫(R_n)` are the coefficients of `coord (F^n x)`. -/
public theorem levCoord_eq_coord (Λ : LocalModel p k Pt) (n : ℕ) (x : Λ.FP)
    (hx : (⇑Λ.frob)^[n] x ∈ Λ.PR) : Λ.levCoord n x = Λ.coord ((⇑Λ.frob)^[n] x) := by
  induction n generalizing x with
  | zero => exact Λ.levCoord_zero x hx
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hx ⊢
    rw [← ih _ hx]
    have h := Λ.levCoord_succ n (Λ.frob x) hx
    rw [Λ.levCoord_frob (n+1) x (by rwa [Function.iterate_succ_apply])] at h
    funext i
    have he := congrFun h i
    change Λ.levCoord (n+1) x i ^ Fintype.card k =
      PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero
        (Λ.levCoord n (Λ.frob x) i) at he
    rw [← FiniteField.PowerSeries.expand_card] at he
    apply PowerSeries.ext
    intro d
    rw [← PowerSeries.coeff_expand_mul _ (Fintype.card_ne_zero (α := k)) _ d, he,
      PowerSeries.coeff_expand_mul]

/-- Both the coefficient parameter and the point coordinates acquire the
same q-th power under a change of level. Pack them into one tuple so that
Frobenius persistence applies to the entire equation. -/
private theorem vanishing_at_higher_level (Λ : LocalModel p k Pt)
    (a : ℕ) (x : Λ.FP) (H : ℕ → MvPowerSeries (Fin Λ.g) k)
    {n : ℕ} (han : a ≤ n) (hn : (⇑Λ.frob)^[n] x ∈ Λ.PR) (m : ℕ) (hm : n ≤ m) :
    evalAt (PowerSeries.X ^ (Fintype.card k ^ (m - a))) H (Λ.levCoord m x) = 0 ↔
    evalAt (PowerSeries.X ^ (Fintype.card k ^ (n - a))) H (Λ.levCoord n x) = 0 := by
  let u (j : ℕ) : PowerSeries k := PowerSeries.X ^ (Fintype.card k ^ (j - a))
  let z (j : ℕ) : Fin (Λ.g + 1) → PowerSeries k := Fin.cons (u j) (Λ.levCoord j x)
  have hu (j) : PowerSeries.constantCoeff (u j) = 0 := by
    unfold u
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
  have hz (j : ℕ) (hj : n ≤ j) : (⇑Λ.frob)^[j] x ∈ Λ.PR := by
    induction j, hj using Nat.le_induction with
    | base => exact hn
    | succ j _ ih => rw [Function.iterate_succ_apply']; exact Λ.frob_mem _ ih
  have hc (j : ℕ) (hj : n ≤ j) (i) : PowerSeries.constantCoeff (Λ.levCoord j x i) = 0 := by
    rw [Λ.levCoord_eq_coord j x (hz j hj)]
    exact Λ.constantCoeff_coord _ (hz j hj) i
  have he (j : ℕ) (hj : n ≤ j) :
      MvPowerSeries.subst (z j) (Chart.pack H) = evalAt (u j) H (Λ.levCoord j x) :=
    Chart.subst_pack H (hu j) (hc j hj)
  change evalAt (u m) H _ = 0 ↔ evalAt (u n) H _ = 0
  rw [← he m hm, ← he n le_rfl]
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hs : z (j+1) = fun i => z j i ^ (Fintype.card k ^ 1) := by
      funext i
      cases i using Fin.cases with
      | zero =>
        simp only [z, u, Fin.cons_zero, show j+1-a = j-a+1 by omega, pow_succ, pow_mul,
          pow_zero, one_mul]
      | succ i =>
        simp only [z, Fin.cons_succ, Λ.levCoord_succ j x (hz j hj),
          FiniteField.PowerSeries.expand_card, pow_one]
    rw [hs]
    exact (sec2_frobenius_persistence_proof (Chart.pack H) (z j)
      (Chart.cons_zero (hu j) (hc j hj)) 1).trans ih

/-- §3, Equations: for `Y` defined over the level `a` there are finitely many series
`H(u, Z) = ∑ u^i H_i(Z)` over `k`, `u = t^{1/q^a}`, testing membership of formal points: a point
`x` with `F^n x ∈ 𝒫(R)`, `n ≥ a`, has level-`n` coordinates `coord(F^n x)` in `s = t^{1/q^n}`, and
`u = s^{q^{n-a}}`. -/
public theorem equations_of_levelClosed (Λ : LocalModel p k Pt) :
    ∀ (a : ℕ) (Y : Set Pt), Y ∈ Λ.LevelClosed a →
      ∃ (l : ℕ) (H : Fin l → ℕ → MvPowerSeries (Fin Λ.g) k),
        ∀ x : Λ.FP, ∀ n : ℕ, a ≤ n → (⇑Λ.frob)^[n] x ∈ Λ.PR →
          (Λ.emb x ∈ Y ↔ ∀ r, evalAt (PowerSeries.X ^ (Fintype.card k ^ (n - a))) (H r)
            (Λ.coord ((⇑Λ.frob)^[n] x)) = 0) := by
  intro a Y hY
  obtain ⟨l, H, hex⟩ := Λ.expansion a Y hY
  refine ⟨l, H, ?_⟩
  intro x n han hn
  obtain ⟨j, haj, hj, he⟩ := hex x
  rw [he, ← Λ.levCoord_eq_coord n x hn]
  apply forall_congr'
  intro r
  -- The requested level can precede the one supplied by expansion.
  exact (vanishing_at_higher_level Λ a x (H r) haj hj (max j n) (le_max_left _ _)).symm.trans
    (vanishing_at_higher_level Λ a x (H r) han hn (max j n) (le_max_right _ _))

/-- The combined membership test of §3, Equations: for a closed `X`, the closure `Y` of its trace
is defined over a finite level `a`, the expanded equations of `Y` test membership of formal points,
and `X` and `Y` have the same trace. -/
public theorem equations (Λ : LocalModel p k Pt) :
    ∀ X : Set Pt, IsClosed X → ∃ a l : ℕ, ∃ H : Fin l → ℕ → MvPowerSeries (Fin Λ.g) k,
      ∀ x : Λ.FP, ∀ n : ℕ, a ≤ n → (⇑Λ.frob)^[n] x ∈ Λ.PR →
        (Λ.emb x ∈ X ↔ ∀ r, evalAt (PowerSeries.X ^ (Fintype.card k ^ (n - a))) (H r)
          (Λ.coord ((⇑Λ.frob)^[n] x)) = 0) := by
  intro X hX
  obtain ⟨a, Y, hY, htr⟩ := Λ.exists_levelClosed_trace X hX
  obtain ⟨l, H, hH⟩ := Λ.equations_of_levelClosed a Y hY
  exact ⟨a, l, H, fun x n han hn => (htr x).symm.trans (hH x n han hn)⟩

end LocalModel

end OrdinaryML
