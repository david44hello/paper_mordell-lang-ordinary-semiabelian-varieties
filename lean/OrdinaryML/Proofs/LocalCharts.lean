-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Proofs.LocalEquations
public import OrdinaryML.Proofs.ChartSeries
public import OrdinaryML.Proofs.ChartLink

/-! # The two local tests on the trace of a closed set

If the equations descend to level a, raise by q^(N+m+a) in the bounded
chart and q^(n+a) in the unbounded one. Thus the parameter of the original
equations is respectively t^(q^(N+m)) and t^(q^n). In the second case it
occupies a separate coordinate, independent of the variable of the centre.
-/

open scoped PowerSeries.WithPiTopology
open PowerSeries

namespace OrdinaryML.Chart

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt]
    (Λ : LocalModel p k Pt)

public theorem forward_mem {x : Λ.FP} (hx : x ∈ Λ.PR) (m : ℕ) :
    (⇑Λ.frob)^[m] x ∈ Λ.PR := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [Function.iterate_succ_apply']; exact Λ.frob_mem _ ih

public theorem coord_iter {x : Λ.FP} (hx : x ∈ Λ.PR) (m : ℕ) :
    Λ.coord ((⇑Λ.frob)^[m] x) = fun i => Λ.coord x i ^ (Fintype.card k ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Λ.coord_frob _ (forward_mem Λ hx m), ih]
    simp only [pow_succ, pow_mul]

private theorem law_zero (i : Fin Λ.g) : MvPowerSeries.constantCoeff (Λ.law i) = 0 := by
  have h := congrFun (Λ.coord_add 0 Λ.PR.zero_mem 0 Λ.PR.zero_mem) i
  have he : Sum.elim (Λ.coord 0) (Λ.coord 0) = (0 : Fin Λ.g ⊕ Fin Λ.g → PowerSeries k) := by
    funext j
    cases j <;> simp [Λ.coord_zero]
  rw [he, MvPowerSeries.subst_zero_eq_C_constantCoeff, zero_add, Λ.coord_zero] at h
  simpa using (congrArg MvPowerSeries.constantCoeff h).symm

public theorem zero_param {k : Type} [Field k] [Fintype k] (m : ℕ) :
    constantCoeff (X ^ (Fintype.card k ^ m) : PowerSeries k) = 0 := by
  rw [map_pow, constantCoeff_X, zero_pow (pow_ne_zero m Fintype.card_ne_zero)]

variable {W : Type} [AddCommGroup W] (e : W →+ Λ.FP) (F : ℤ →+ AddAut W)
    (hf : ∀ x, e (F 1 x) = Λ.frob (e x))

include hf in
public theorem iter (n : ℕ) (x : W) : e (F n x) = (⇑Λ.frob)^[n] (e x) := by
  induction n with
  | zero => simp only [Int.natCast_zero, map_zero, AddAut.zero_apply, Function.iterate_zero_apply]
  | succ n ih =>
    rw [show ((n+1 : ℕ) : ℤ) = 1 + n by omega, map_add, AddAut.add_apply, hf, ih,
      Function.iterate_succ_apply']

include hf in
public theorem test (Y : Set Pt) (hY : IsClosed Y) :
    ∃ a l : ℕ, ∃ H : Fin l → ℕ → MvPowerSeries (Fin Λ.g) k,
      ∀ (n : ℕ) (x : W) (w : Λ.FP), e (F (↑n + ↑a) x) = w → w ∈ Λ.PR →
        (Λ.emb (e x) ∈ Y ↔ ∀ r, evalAt (X ^ (Fintype.card k ^ n)) (H r) (Λ.coord w) = 0) := by
  obtain ⟨a, l, H, h⟩ := Λ.equations Y hY
  refine ⟨a, l, H, ?_⟩
  intro n x w he hw
  rw [← Nat.cast_add, iter Λ e F hf] at he
  subst w
  simpa only [Nat.add_sub_cancel] using h (e x) (n+a) (by omega) hw

include hf in
public theorem bounded {M : Set W} (hM : ∀ x ∈ M, e x ∈ Λ.PR)
    (Y : Set Pt) (hY : IsClosed Y) (N : ℕ) (y : W) (hy : F N y ∈ M) :
    ∃ d l : ℕ, ∃ H : Fin l → ℕ → MvPowerSeries (Fin d) k, ∃ Z : W → Fin d → PowerSeries k,
      (∀ v ∈ M, ∀ s, constantCoeff (Z v s) = 0) ∧
      (∀ v ∈ M, ∀ m : ℕ, Z (F (m : ℤ) v) = fun s => Z v s ^ (Fintype.card k ^ m)) ∧
      (∀ v ∈ M, ∀ m : ℕ, Λ.emb (e (y + F (-(N : ℤ) - m) v)) ∈ Y ↔
        ∀ r, evalAt (X ^ (Fintype.card k ^ m)) (H r) (Z v) = 0) := by
  obtain ⟨a, l, H, h⟩ := test Λ e F hf Y hY
  let c := e (F a (F N y))
  have hc : c ∈ Λ.PR := by
    unfold c
    rw [iter Λ e F hf]
    exact forward_mem Λ (hM _ hy) a
  let A : MvPowerSeries (Fin (Λ.g+1)) k := MvPowerSeries.X 0 ^ (Fintype.card k ^ N)
  have hA : MvPowerSeries.constantCoeff A = 0 := by
    unfold A
    rw [map_pow, MvPowerSeries.constantCoeff_X,
      zero_pow (pow_ne_zero N Fintype.card_ne_zero)]
  choose G hG using fun r => translated Λ.law (law_zero Λ) (Λ.coord c)
    (Λ.constantCoeff_coord _ hc) A hA id (H r)
  let Z (v : W) := Λ.coord (e (F a v))
  have hv' (v) (hv : v ∈ M) : e (F a v) ∈ Λ.PR := by
    rw [iter Λ e F hf]
    exact forward_mem Λ (hM _ hv) _
  have hz (v) (hv : v ∈ M) := Λ.constantCoeff_coord _ (hv' v hv)
  refine ⟨Λ.g, l, G, Z, hz, ?_, ?_⟩
  · intro v hv m
    unfold Z
    rw [← AddAut.add_apply, ← map_add F, add_comm, map_add, AddAut.add_apply, iter Λ e F hf m,
      coord_iter Λ (hv' v hv)]
  intro v hv m
  have he : e (F (↑(m+N : ℕ) + ↑a) (y + F (-(N : ℤ) - m) v)) =
      e (F a v) + (⇑Λ.frob)^[m] c := by
    rw [map_add (F _), map_add e, ← AddAut.add_apply, ← map_add F,
      show (↑(m+N : ℕ) + (a : ℤ)) + (-(N : ℤ) - m) = a by omega, add_comm]
    unfold c
    rw [← iter Λ e F hf, ← AddAut.add_apply, ← map_add F, ← AddAut.add_apply, ← map_add F,
      show (m : ℤ) + a + N = ↑(m+N : ℕ) + (a : ℤ) by omega]
  rw [h (m+N) _ _ he (Λ.PR.add_mem (hv' v hv) (forward_mem Λ hc m)),
    Λ.coord_add _ (hv' v hv) _ (forward_mem Λ hc m), coord_iter Λ hc m]
  apply forall_congr'
  intro r
  have hw := MvPowerSeries.hasSubst_of_constantCoeff_zero
    (cons_zero (zero_param (k := k) m) (hz v hv))
  rw [hG r _ _ (zero_param m) (hz v hv)]
  simp only [A, MvPowerSeries.subst_pow hw, MvPowerSeries.subst_X hw, Fin.cons_zero,
    power_subst, pow_add, pow_mul, Function.comp_id]


include hf in
public theorem unbounded {M : Set W} (hM : ∀ x ∈ M, e x ∈ Λ.PR)
    (Y : Set Pt) (hY : IsClosed Y) (y : W) (hy : y ∈ M) :
    ∃ d l : ℕ, ∃ H : Fin l → ℕ → MvPowerSeries (Fin d) k, ∃ Z : ℕ → W → Fin d → PowerSeries k,
      (∀ n, ∀ v ∈ M, ∀ s, constantCoeff (Z n v s) = 0) ∧
      (∀ n, ∀ v ∈ M, ∀ m : ℕ,
        Z (n + m) (F (m : ℤ) v) = fun s => Z n v s ^ (Fintype.card k ^ m)) ∧
      (∀ n : ℕ, ∀ v ∈ M, Λ.emb (e (F (-(n : ℤ)) v)) ∈ Y ↔
        ∀ r, evalAt 0 (H r) (Z n v) = 0) ∧
      (∀ n : ℕ, ∀ v ∈ M, ∀ m : ℕ,
        Λ.emb (e (F (-(n : ℤ)) v + F ((m : ℤ) - n) y)) ∈ Y ↔
        ∀ r, evalAt (X ^ (Fintype.card k ^ m)) (H r) (Z n v) = 0) := by
  obtain ⟨a, l, H, h⟩ := test Λ e F hf Y hY
  let D (v : W) := e (F a v)
  have hD (v) (hv : v ∈ M) : D v ∈ Λ.PR := by
    unfold D
    rw [iter Λ e F hf]
    exact forward_mem Λ (hM _ hv) _
  let A : MvPowerSeries (Fin (Λ.g+1+1)) k := MvPowerSeries.X (0 : Fin (Λ.g+1)).succ
  choose G hG using fun r => translated Λ.law (law_zero Λ) (Λ.coord (D y))
    (Λ.constantCoeff_coord _ (hD y hy)) A (MvPowerSeries.constantCoeff_X _) Fin.succ (H r)
  let Z (n : ℕ) (v : W) : Fin (Λ.g+1) → PowerSeries k :=
    Fin.cons (X ^ (Fintype.card k ^ n)) (Λ.coord (D v))
  have hz (n : ℕ) (v) (hv : v ∈ M) : ∀ i, constantCoeff (Z n v i) = 0 :=
    cons_zero (zero_param n) (Λ.constantCoeff_coord _ (hD v hv))
  have hEval (n : ℕ) (v) (hv : v ∈ M) (r : Fin l) (u : PowerSeries k)
      (hu : constantCoeff u = 0) :
      evalAt u (G r) (Z n v) =
        evalAt (X ^ (Fintype.card k ^ n)) (H r)
          (fun i => MvPowerSeries.subst
            (Sum.elim (Λ.coord (D v)) (fun j => subst u (Λ.coord (D y) j))) (Λ.law i)) := by
    rw [hG r _ _ hu (hz n v hv)]
    have hw := MvPowerSeries.hasSubst_of_constantCoeff_zero (cons_zero hu (hz n v hv))
    simp only [A, MvPowerSeries.subst_X hw, Fin.cons_succ, Z, Fin.cons_zero, Function.comp_def]
  refine ⟨Λ.g+1, l, G, Z, hz, ?_, ?_, ?_⟩
  · intro n v hv m
    have he : D (F m v) = (⇑Λ.frob)^[m] (D v) := by
      unfold D
      rw [← AddAut.add_apply, ← map_add F, add_comm, map_add, AddAut.add_apply, iter Λ e F hf m]
    funext i
    cases i using Fin.cases with
    | zero => simp only [Z, Fin.cons_zero, pow_add, pow_mul]
    | succ i => simp only [Z, Fin.cons_succ, he, coord_iter Λ (hD v hv) m]
  · intro n v hv
    have he : e (F (↑n + ↑a) (F (-(n : ℤ)) v)) = D v := by
      rw [← AddAut.add_apply, ← map_add F, show (n : ℤ) + a + -n = a by omega]
    have he₀ := Λ.coord_add _ (hD v hv) 0 Λ.PR.zero_mem
    rw [add_zero, Λ.coord_zero] at he₀
    rw [h n _ _ he (hD v hv), he₀]
    apply forall_congr'
    intro r
    rw [hEval n v hv r _ (map_zero _)]
    have hzero (j) : subst (0 : PowerSeries k) (Λ.coord (D y) j) = 0 :=
      subst_zero_of_constantCoeff_zero (Λ.constantCoeff_coord _ (hD y hy) _)
    simp_rw [hzero]
    rfl
  · intro n v hv m
    have he : e (F (↑n + ↑a) (F (-(n : ℤ)) v + F ((m : ℤ) - n) y)) =
        D v + (⇑Λ.frob)^[m] (D y) := by
      rw [map_add (F _), map_add e, ← AddAut.add_apply, ← map_add F,
        show (n : ℤ) + a + -n = a by omega, ← AddAut.add_apply, ← map_add F,
        show (n : ℤ) + a + (m - (n : ℤ)) = m + (a : ℤ) by omega]
      unfold D
      rw [← iter Λ e F hf, ← AddAut.add_apply, ← map_add F]
    rw [h n _ _ he (Λ.PR.add_mem (hD v hv) (forward_mem Λ (hD y hy) m)),
      Λ.coord_add _ (hD v hv) _ (forward_mem Λ (hD y hy) m), coord_iter Λ (hD y hy) m]
    apply forall_congr'
    intro r
    rw [hEval n v hv r _ (zero_param m)]
    simp only [power_subst]

end OrdinaryML.Chart
