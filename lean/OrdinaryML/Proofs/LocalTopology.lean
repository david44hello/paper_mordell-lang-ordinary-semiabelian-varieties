-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Proofs.LocalModule

/-! # The topology of the union of inverse images

Give the union the final topology of the maps from a fixed finite
power of the p-adic integers, parametrizing M followed by any integral
iterate of Frobenius. These maps see all levels. They make M compact
and every orbit shift continuous by construction.
-/

open Set Topology Filter
open scoped PowerSeries.WithPiTopology

namespace OrdinaryML.Chart

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt]
    (Λ : LocalModel p k Pt)

variable (M : Submodule ℤ_[p] Λ.FP) (hMR : M ≤ Λ.PR) (hFM : ∀ x ∈ M, Λ.frob x ∈ M)
    {W : Type} [AddCommGroup W] (e : W →+ Λ.FP) (he : Function.Injective e)
    (F : ℤ →+ AddAut W) (hf : ∀ x, e (F 1 x) = Λ.frob (e x))
    (L : M →+ W) (hL : ∀ x : M, e (L x) = x)
    {r : ℕ} (P : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] M)

include hMR hf hL in
private theorem closed_level (Y : Set Pt) (hY : IsClosed Y) (j : ℤ) :
    IsClosed {t | Λ.emb (e (F j (L (P t)))) ∈ Y} := by
  obtain ⟨a, l, H, h⟩ := test Λ e F hf Y hY
  let n := (-j).toNat
  let m := ((n : ℤ) + a + j).toNat
  have heq (t) : e (F (↑n + ↑a) (F j (L (P t)))) = (⇑Λ.frob)^[m] (P t) := by
    rw [← AddAut.add_apply, ← map_add F, show (n : ℤ) + a + j = m by dsimp [m, n]; omega,
      iter Λ e F hf, hL]
  let z (t) := Λ.coord ((⇑Λ.frob)^[m] (P t))
  have hm (t) := forward_mem Λ (hMR (P t).2) m
  have hz (t) := Λ.constantCoeff_coord _ (hm t)
  have hc (i) : Continuous fun t => z t i := by
    simp only [z, coord_iter Λ (hMR (P _).2)]
    exact ((continuous_apply i).comp (continuous_params Λ M hMR P)).pow _
  simp_rw [h n _ _ (heq _) (hm _), ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_eq _ continuous_const
  let u : PowerSeries k := PowerSeries.X ^ (Fintype.card k ^ n)
  let w (t) : Fin (Λ.g+1) → PowerSeries k := Fin.cons u (z t)
  have hw (t) := cons_zero (zero_param (k := k) n) (hz t)
  have hcw (i) : Continuous fun t => w t i := by
    cases i using Fin.cases with
    | zero => simp only [w, Fin.cons_zero]; exact continuous_const
    | succ i => simp only [w, Fin.cons_succ]; exact hc i
  have hcont := continuous_subst_tuple w hw hcw (pack (H i))
  convert hcont using 1
  funext t
  exact (subst_pack (H i) (zero_param n) (hz t)).symm

include he hf hL hFM in
private theorem lift_forward (x : M) (n : ℕ) : F (n : ℤ) (L x) ∈ range L := by
  have hm : (⇑Λ.frob)^[n] x ∈ M := by
    induction n with
    | zero => exact x.2
    | succ n ih => rw [Function.iterate_succ_apply']; exact hFM _ ih
  exact ⟨⟨_, hm⟩, he (by rw [hL, iter Λ e F hf, hL])⟩

include he hf hL hMR hFM in
private theorem open_level [Module.Finite ℤ_[p] M] (j : ℤ) (y : W) (c : ℕ) :
    IsOpen {t | F j (L (P t)) - y ∈ F (c : ℤ) '' range L} := by
  let b := ((c : ℤ) - j).toNat
  let d := (j - (c : ℤ)).toNat
  obtain ⟨a, ha, h⟩ := covers_iter Λ M hMR hFM b
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨v, hv, hvt⟩ := ht
  filter_upwards [small_parameters ha t] with s hs
  obtain ⟨z, hz⟩ := hs
  obtain ⟨x, hx⟩ := h (P z)
  have hx' : F (b : ℤ) (L x) = L (P (s - t)) := by
    apply he
    rw [iter Λ e F hf, hL, hL, hz, map_smul, hx]
  have hd := lift_forward Λ M hFM e he F hf L hL x d
  refine ⟨F (d : ℤ) (L x) + v, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hd
    obtain ⟨w, hw⟩ := hv
    exact ⟨u + w, by rw [map_add, hu, hw]⟩
  · rw [map_add, hvt, ← AddAut.add_apply, ← map_add F,
      show (c : ℤ) + d = j + b by dsimp [b, d]; omega,
      map_add F, AddAut.add_apply, hx', map_sub, map_sub, map_sub, sub_add_sub_cancel]

include he hf hL hMR hFM in
public theorem topology [Module.Finite ℤ_[p] M] :
    ∃ _ : TopologicalSpace W,
    IsCompact (range L) ∧
    (∀ y ∈ range L, ∀ c : ℕ, {w | w - y ∈ F (c : ℤ) '' range L} ∈ 𝓝[range L] y) ∧
    (∀ Y : Set Pt, IsClosed Y → IsClosed {x | Λ.emb (e x) ∈ Y}) ∧
    (∀ j : ℤ, Continuous (F j)) := by
  obtain ⟨r, P, hp⟩ := Module.Finite.exists_fin' ℤ_[p] M
  let q (j : ℤ) (t : Fin r → ℤ_[p]) := F j (L (P t))
  let τ : TopologicalSpace W := ⨆ j, TopologicalSpace.coinduced (q j) inferInstance
  have hq (j : ℤ) : Continuous (q j) :=
    continuous_le_rng (le_iSup (fun j => TopologicalSpace.coinduced (q j) inferInstance) j)
      continuous_coinduced_rng
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · have h0 : range (q 0) = range L := by
      simp only [q, map_zero, AddAut.zero_apply]
      exact hp.range_comp L
    rw [← h0]
    exact isCompact_range (hq 0)
  · intro y _ c
    have hopen : IsOpen {w | w - y ∈ F (c : ℤ) '' range L} := by
      apply isOpen_iSup_iff.mpr
      intro j
      apply isOpen_coinduced.mpr
      exact open_level Λ M hMR hFM e he F hf L hL P j y c
    apply mem_nhdsWithin_of_mem_nhds
    exact hopen.mem_nhds ⟨0, ⟨0, map_zero L⟩, by simp⟩
  · intro Y hY
    apply isClosed_iSup_iff.mpr
    intro j
    apply isClosed_coinduced.mpr
    exact closed_level Λ M hMR e F hf L hL P Y hY j
  · intro j
    apply continuous_iSup_dom.mpr
    intro i
    apply continuous_coinduced_dom.mpr
    simpa only [q, map_add F, AddAut.add_apply, Function.comp_def] using hq (j+i)

end OrdinaryML.Chart
