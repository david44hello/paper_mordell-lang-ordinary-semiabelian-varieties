-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Proofs.Stage2

/-! # From finitely many formal points to a compact integral module

A common shift puts the generators in the integral group. The monic
relation bounds the number of their iterates needed in the span.
Contraction holds for every nonzero scalar of the p-adic integers.
For integer scalars this lets us cancel on the ambient group using only
additivity of Frobenius outside the integral level.
-/

open Set Filter Topology Polynomial
open scoped PowerSeries.WithPiTopology

namespace OrdinaryML
namespace Chart

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt]
    (Λ : LocalModel p k Pt)

private theorem common_level (s : Finset Λ.FP) :
    ∃ N : ℕ, ∀ x ∈ s, (⇑Λ.frob)^[N] x ∈ Λ.PR := by
  choose n hn using Λ.exists_frob_pow_mem
  obtain ⟨N, hN⟩ := (s.finite_toSet.image n).bddAbove
  refine ⟨N, fun x hx => ?_⟩
  have h := forward_mem Λ (hn x) (N - n x)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (hN (mem_image_of_mem n hx))] at h
  exact h

private theorem recurrence {P : ℤ[X]} (hp : P.Monic)
    (h0 : aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0)
    (M : Submodule ℤ_[p] Λ.FP) (y : Λ.FP)
    (hy : ∀ i < P.natDegree, (⇑Λ.frob)^[i] y ∈ M) :
    (⇑Λ.frob)^[P.natDegree] y ∈ M := by
  have he := congrArg (fun f : AddMonoid.End Λ.FP => f y) h0
  change aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P y = 0 at he
  rw [aeval_add_end_apply, Finset.sum_range_succ, hp.coeff_natDegree, one_zsmul] at he
  rw [show (⇑Λ.frob)^[P.natDegree] y = _ from eq_neg_of_add_eq_zero_right he]
  apply M.neg_mem
  exact M.sum_mem fun i hi => M.toAddSubgroup.zsmul_mem (hy i (Finset.mem_range.mp hi)) _

private theorem forward_span {P : ℤ[X]} (hp : P.Monic)
    (h0 : aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0)
    (S : Set Λ.FP) (hS : S.Finite) (hR : S ⊆ Λ.PR) :
    ∃ M : Submodule ℤ_[p] Λ.FP, M ≤ Λ.PR ∧ M.FG ∧ (∀ x ∈ M, Λ.frob x ∈ M) ∧ S ⊆ M := by
  let T := ⋃ i ∈ Iio P.natDegree, (⇑Λ.frob)^[i] '' S
  let M := Submodule.span ℤ_[p] T
  have hM : M ≤ Λ.PR := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨i, _, y, hy, rfl⟩ := mem_iUnion₂.mp hx
    exact forward_mem Λ (hR hy) _
  have hall (y) (hy : y ∈ S) (i : ℕ) : (⇑Λ.frob)^[i] y ∈ M := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hlt : i < P.natDegree
      · exact Submodule.subset_span (mem_iUnion₂.mpr ⟨i, hlt, y, hy, rfl⟩)
      have hr := recurrence Λ hp h0 M ((⇑Λ.frob)^[i-P.natDegree] y) (by
        intro j hj
        rw [← Function.iterate_add_apply]
        exact ih _ (by omega))
      rwa [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_not_gt hlt)] at hr
  refine ⟨M, hM, Submodule.fg_span ((finite_Iio P.natDegree).biUnion
    fun _ _ => hS.image _), ?_, fun y hy => hall y hy 0⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, _, y, hy, rfl⟩ := mem_iUnion₂.mp hx
    rw [← Function.iterate_succ_apply' (⇑Λ.frob)]
    exact hall y hy _
  | zero => rw [map_zero]; exact M.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
  | smul a x hx ih => rw [frob_smul Λ (hM hx)]; exact M.smul_mem a ih

variable (M : Submodule ℤ_[p] Λ.FP) (hMR : M ≤ Λ.PR) (hFM : ∀ x ∈ M, Λ.frob x ∈ M)

include hMR in
public theorem compact_of_fg (hfg : M.FG) : IsCompact (Λ.coord '' (M : Set Λ.FP)) := by
  let _ : Module.Finite ℤ_[p] M := Module.Finite.of_fg hfg
  obtain ⟨r, P, hP⟩ := Module.Finite.exists_fin' ℤ_[p] M
  have he : range (fun t => Λ.coord (P t)) = Λ.coord '' (M : Set Λ.FP) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, (P t).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨t, ht⟩ := hP ⟨y, hy⟩
      exact ⟨t, by simp only [ht]⟩
  rw [← he]
  exact isCompact_range (continuous_params Λ M hMR P)

include hMR in
/-- For a finitely generated integral M and a nonzero scalar a, the proof uses
compactness of the coordinate image of the complement of aM in M.
Take its inverse image in a finite power of the p-adic integers. -/
private theorem scalar_neighbourhood (hfg : M.FG) (a : ℤ_[p]) (ha : a ≠ 0) :
    ∃ U : Set (Fin Λ.g → PowerSeries k), U ∈ 𝓝 0 ∧
      ∀ x ∈ M, Λ.coord x ∈ U → ∃ y ∈ M, x = a • y := by
  let _ : Module.Finite ℤ_[p] M := Module.Finite.of_fg hfg
  obtain ⟨r, P, hP⟩ := Module.Finite.exists_fin' ℤ_[p] M
  let B := {t | ∃ y : M, P t = a • y}
  have hb : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨y, hy⟩
    filter_upwards [small_parameters ha t] with u hu
    obtain ⟨v, hv⟩ := hu
    refine ⟨P v + y, ?_⟩
    rw [← sub_add_cancel u t, hv, map_add, map_smul, hy, smul_add]
  let C := (fun t => Λ.coord (P t)) '' Bᶜ
  have hc : IsClosed C :=
    (hb.isClosed_compl.isCompact.image (continuous_params Λ M hMR P)).isClosed
  have hz : (0 : Fin Λ.g → PowerSeries k) ∉ C := by
    rintro ⟨t, ht, h⟩
    have he : P t = 0 := Subtype.ext (Λ.coord_injOn (hMR (P t).2) Λ.PR.zero_mem
      (h.trans Λ.coord_zero.symm))
    exact ht ⟨0, he.trans (smul_zero _).symm⟩
  refine ⟨Cᶜ, hc.isOpen_compl.mem_nhds hz, ?_⟩
  intro x hx h
  obtain ⟨t, ht⟩ := hP ⟨x, hx⟩
  have hbt : t ∈ B := by
    by_contra hh
    exact h ⟨t, hh, by simp only [ht]⟩
  obtain ⟨y, hy⟩ := hbt
  exact ⟨_, y.2, congrArg Subtype.val (ht.symm.trans hy)⟩

private theorem contract_coords (x : ℕ → Λ.FP) (hx : ∀ i, x i ∈ Λ.PR)
    (m : ℕ → ℕ) (hm : ∀ i, i ≤ m i) :
    Tendsto (fun i => Λ.coord ((⇑Λ.frob)^[m i] (x i))) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto k _ _ _).mpr
  intro d
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop d] with i hi
  have hd : d < Fintype.card k ^ m i :=
    (hi.trans_le (hm i)).trans ((m i).lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left Fintype.one_lt_card _))
  rw [coord_iter Λ (hx i), Pi.zero_apply, map_zero]
  exact (PowerSeries.X_pow_dvd_iff.mp
    (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (Λ.constantCoeff_coord _ (hx i) j))
      (Fintype.card k ^ m i)) d hd).symm

include hMR hFM in
/-- Equation (5), in the stronger form for all nonzero p-adic scalars. -/
public theorem contraction (hfg : M.FG) (a : ℤ_[p]) (ha : a ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ M, ∃ y ∈ M, (⇑Λ.frob)^[n] x = a • y := by
  obtain ⟨U, hu, hu'⟩ := scalar_neighbourhood Λ M hMR hfg a ha
  by_contra! h
  choose m hm x hx hf using h
  have ht := contract_coords Λ x (fun i => hMR (hx i)) m hm
  obtain ⟨i, hi⟩ := (ht.eventually (show ∀ᶠ z in 𝓝 0, z ∈ U from hu)).exists
  have hmem (n : ℕ) : (⇑Λ.frob)^[n] (x i) ∈ M := by
    induction n with
    | zero => exact hx i
    | succ n ih => rw [Function.iterate_succ_apply']; exact hFM _ ih
  obtain ⟨y, hy, he⟩ := hu' _ (hmem (m i)) hi
  exact hf i y hy he

/-- A monic Frobenius relation alone rules out torsion on formal points.
For nonzero n, inside a finite forward span the subgroup killed by n is finitely
generated over the Noetherian ring of p-adic integers. Contraction by
the scalar n sends a Frobenius iterate of this subgroup to zero. -/
public theorem torsion_free_of_monic {P : ℤ[X]} (hp : P.Monic)
    (h0 : aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0)
    (x : Λ.FP) (n : ℕ) (hn : n ≠ 0) (hx : n • x = 0) : x = 0 := by
  obtain ⟨d, hd⟩ := Λ.exists_frob_pow_mem x
  let z := (⇑Λ.frob)^[d] x
  obtain ⟨M, hM, hfg, hf, hz⟩ := forward_span Λ hp h0 {z} (Set.finite_singleton z)
    (Set.singleton_subset_iff.mpr hd)
  let N : Submodule ℤ_[p] Λ.FP :=
    { carrier := {y | y ∈ M ∧ n • y = 0}
      zero_mem' := ⟨M.zero_mem, smul_zero _⟩
      add_mem' := fun {a b} ha hb => ⟨M.add_mem ha.1 hb.1, by rw [smul_add, ha.2, hb.2, zero_add]⟩
      smul_mem' := fun r y hy => ⟨M.smul_mem r hy.1, by rw [smul_comm, hy.2, smul_zero]⟩ }
  have hle : N ≤ M := fun _ h => h.1
  have hF : ∀ y ∈ N, Λ.frob y ∈ N := fun y hy =>
    ⟨hf y hy.1, by rw [← map_nsmul, hy.2, map_zero]⟩
  have hzN : z ∈ N := by
    refine ⟨hz (Set.mem_singleton _), ?_⟩
    change n • (⇑Λ.frob)^[d] x = 0
    clear hz hd z
    induction d with
    | zero => exact hx
    | succ d ih => rw [Function.iterate_succ_apply', ← map_nsmul, ih, map_zero]
  obtain ⟨b, hb⟩ := contraction Λ N (hle.trans hM) hF (hfg.of_le hle) n
    (Nat.cast_ne_zero.mpr hn)
  obtain ⟨y, hy, he⟩ := hb b le_rfl z hzN
  have hz0 : z = 0 := by
    apply Λ.frob.injective.iterate b
    rw [he, Nat.cast_smul_eq_nsmul, show n • y = 0 from hy.2,
      Function.iterate_fixed (map_zero Λ.frob)]
  apply Λ.frob.injective.iterate d
  rw [Function.iterate_fixed (map_zero Λ.frob)]
  exact hz0

private theorem cancel_int (htf : ∀ x : Λ.FP, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0)
    {x y : Λ.FP} {m : ℤ} (hm : m ≠ 0) (h : m • x = m • y) : x = y := by
  apply sub_eq_zero.mp
  apply htf _ m.natAbs (Int.natAbs_ne_zero.mpr hm)
  have hz : m • (x-y) = 0 := by rw [smul_sub, h, sub_self]
  rw [← natCast_zsmul, Int.natCast_natAbs]
  rcases le_total 0 m with hm' | hm'
  · rwa [abs_of_nonneg hm']
  · rw [abs_of_nonpos hm', neg_smul, hz, neg_zero]

include hMR hFM in
/-- Division in the ambient group. Only integer scalars must commute with
Frobenius outside the integral level. -/
public theorem division_iff (hfg : M.FG)
    (htf : ∀ x : Λ.FP, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0) (x : Λ.FP) :
    x ∈ Λ.V M ↔ ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ M := by
  let f : AddMonoid.End Λ.FP := Λ.frob.toAddMonoidHom
  have hpow (n : ℕ) (x : Λ.FP) : (f ^ n) x = (⇑Λ.frob)^[n] x :=
    congrFun (AddMonoid.End.coe_pow _ f n) x
  have hz (n : ℕ) (m : ℤ) : (⇑Λ.frob)^[n] (m • x) = m • (⇑Λ.frob)^[n] x := by
    rw [← hpow, ← hpow, map_zsmul]
  constructor
  · rintro ⟨n, hn⟩
    let _ : Module.Finite ℤ_[p] M := Module.Finite.of_fg hfg
    obtain ⟨a, ha, h⟩ := covers_iter Λ M hMR hFM n
    let u := (↑(PadicInt.unitCoeff ha)⁻¹ : ℤ_[p])
    obtain ⟨y, hy⟩ := h (u • (⟨_, hn⟩ : M))
    have he : a * u = (p : ℤ_[p]) ^ a.valuation := by
      conv_lhs => lhs; rw [PadicInt.unitCoeff_spec ha]
      rw [mul_comm (↑(PadicInt.unitCoeff ha) : ℤ_[p]), mul_assoc, Units.mul_inv, mul_one]
    let m := (p : ℤ) ^ a.valuation
    refine ⟨m, pow_ne_zero _ (Int.ofNat_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero), ?_⟩
    have hm : m • x = (y : Λ.FP) := by
      apply Λ.frob.injective.iterate n
      rw [hz, hy, ← mul_smul, he, ← Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_pow, Int.cast_natCast]
      rfl
    exact hm.symm ▸ y.2
  · rintro ⟨m, hm, hx⟩
    obtain ⟨n, h⟩ := contraction Λ M hMR hFM hfg (m : ℤ_[p]) (Int.cast_ne_zero.mpr hm)
    obtain ⟨y, hy, he⟩ := h n le_rfl _ hx
    rw [hz, Int.cast_smul_eq_zsmul] at he
    exact ⟨n, (cancel_int Λ htf hm he).symm ▸ hy⟩

end Chart

open Chart

public theorem local_module_from_points_proof {p : ℕ} [Fact p.Prime]
    {k : Type} [Field k] [Fintype k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
    {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt] (Λ : LocalModel p k Pt)
    (hP : ∃ P : ℤ[X], IsGoodPoly P ∧ aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0)
    (htf : ∀ x : Λ.FP, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0)
    (s : Finset Λ.FP) :
    ∃ M : Submodule ℤ_[p] Λ.FP, M ≤ Λ.PR ∧ M.FG ∧ (∀ x ∈ M, Λ.frob x ∈ M) ∧
      IsCompact (Λ.coord '' (M : Set Λ.FP)) ∧
      ∀ x : Λ.FP, (∃ n : ℤ, n ≠ 0 ∧ n • x ∈ AddSubgroup.closure (s : Set Λ.FP)) → x ∈ Λ.V M := by
  obtain ⟨P, hp, h0⟩ := hP
  obtain ⟨N, hN⟩ := common_level Λ s
  let f : AddMonoid.End Λ.FP := Λ.frob.toAddMonoidHom
  let g := f ^ N
  have hg (x) : g x = (⇑Λ.frob)^[N] x := congrFun (AddMonoid.End.coe_pow _ f N) x
  have hR : g '' (s : Set Λ.FP) ⊆ Λ.PR := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hg]
    exact hN _ hx
  obtain ⟨M, hMR, hfg, hFM, hS⟩ := forward_span Λ hp.1 h0 _ (s.finite_toSet.image g) hR
  refine ⟨M, hMR, hfg, hFM, compact_of_fg Λ M hMR hfg, ?_⟩
  rintro x ⟨m, hm, hx⟩
  have hle : AddSubgroup.closure (s : Set Λ.FP) ≤ M.toAddSubgroup.comap g :=
    AddSubgroup.closure_le _ |>.mpr (fun y hy => hS (mem_image_of_mem g hy))
  have hmem : g (m • x) ∈ M := hle hx
  rw [map_zsmul] at hmem
  obtain ⟨n, hn⟩ := (division_iff Λ M hMR hFM hfg htf (g x)).mpr ⟨m, hm, hmem⟩
  rw [hg, ← Function.iterate_add_apply] at hn
  exact ⟨n+N, hn⟩

end OrdinaryML
