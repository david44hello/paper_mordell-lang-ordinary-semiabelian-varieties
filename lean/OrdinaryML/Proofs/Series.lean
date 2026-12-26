-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Topology.ContinuousOn
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! # Uniform separation of the coefficient variable

A finite generating prefix controls the ideal of the entire sequence. At degree
`n + i` with `Q ∣ n` and `i` in this prefix of indices below Q, terms before `i` vanish by sparsity.
Terms after `i` vanish by induction on `n`. This proves the separation directly,
without having to pass to limits in an ideal.
-/

open PowerSeries

namespace Separation

variable {A k : Type*} [CommRing A] [CommRing k]

private theorem generatingPrefix [IsNoetherianRing A] (H : ℕ → A) :
    ∃ b : ℕ, ∀ I : Ideal A, (∀ i < b, H i ∈ I) → ∀ j, H j ∈ I := by
  let chain : ℕ →o Ideal A :=
    { toFun := fun n => Ideal.span (H '' Set.Iio n)
      monotone' := fun _ _ h => Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio h)) }
  obtain ⟨b, hb⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) chain
  refine ⟨b, fun I hi j => ?_⟩
  have hle : chain b ≤ I := Ideal.span_le.mpr (by
    rintro _ ⟨i, hi', rfl⟩
    exact hi i hi')
  apply hle
  rw [hb (b + j + 1) (by omega)]
  exact Ideal.subset_span ⟨j, show j < b + j + 1 by omega, rfl⟩

private theorem isolate {Q n i : ℕ} (hi : i < Q) (hn : Q ∣ n)
    (f : ℕ → PowerSeries k)
    (hs : ∀ j m, ¬ Q ∣ m → coeff m (f j) = 0)
    (he : ∀ d, ∑ j ∈ Finset.range (d + 1), coeff (d - j) (f j) = 0)
    (hprev : ∀ j m, m < n → coeff m (f j) = 0) :
    coeff n (f i) = 0 := by
  have hz := he (n + i)
  rw [Finset.sum_eq_single i, Nat.add_sub_cancel] at hz
  · exact hz
  · intro j hj hji
    have hj' := Finset.mem_range.mp hj
    rcases lt_or_gt_of_ne hji with h | h
    · apply hs
      rw [Nat.add_sub_assoc h.le, Nat.dvd_add_right hn]
      intro hd
      have := Nat.eq_zero_of_dvd_of_lt hd (show i - j < Q by omega)
      omega
    · exact hprev j _ (by omega)
  · exact fun h => (h (Finset.mem_range.mpr (by omega))).elim

/-- A uniform separation bound for a finite family of series over a Noetherian
coefficient ring. The evaluation homomorphism may vary after the bound is fixed.
The sum is the degree-`d` coefficient of the evaluated series. -/
public theorem sparse_separation [IsNoetherianRing A] {ι : Type*} [Finite ι]
    (H : ι → ℕ → A) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ Q : ℕ, b < Q → ∀ φ : A →+* PowerSeries k,
      ∀ r : ι, (∀ i m, ¬ Q ∣ m → coeff m (φ (H r i)) = 0) →
      (∀ d, ∑ i ∈ Finset.range (d + 1), coeff (d - i) (φ (H r i)) = 0) →
      ∀ i, φ (H r i) = 0 := by
  choose bounds hb using fun r => generatingPrefix (H r)
  obtain ⟨B, hB⟩ := (Set.finite_range bounds).bddAbove
  refine ⟨B + 1, Nat.succ_pos _, ?_⟩
  intro Q hQ φ r hs he
  have van : ∀ n : ℕ, ∀ j, (X : PowerSeries k) ^ n ∣ φ (H r j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      let I := (Ideal.span {(X : PowerSeries k) ^ (n + 1)}).comap φ
      have hprev : ∀ j m, m < n → coeff m (φ (H r j)) = 0 :=
        fun j => X_pow_dvd_iff.mp (ih j)
      have hgen : ∀ i < bounds r, H r i ∈ I := by
        intro i hi
        unfold I
        rw [Ideal.mem_comap, Ideal.mem_span_singleton, X_pow_dvd_iff]
        intro m hm
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | rfl
        · exact hprev i m h
        by_cases hd : Q ∣ m
        · have := hB (Set.mem_range_self r)
          exact isolate (by omega) hd (fun j => φ (H r j)) hs he hprev
        · exact hs i m hd
      intro j
      exact Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp (hb r I hgen j))
  intro i
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (van (n + 1) i) n (Nat.lt_succ_self _)

variable {σ ι : Type*} [Finite σ] [Finite ι]

/-- Separation for genuine multivariate formal power series. Write the input
as `H r i` for its coefficients in the distinguished variable. The remaining
coordinates are `z_s(t^Q)`, where each `z_s` has zero constant term. This
parametrizes all tuples with entries in `t^Q k[[t^Q]]`. Specialization in the
distinguished variable is tested by its finite convolution at every degree. -/
public theorem formal_separation [IsNoetherianRing k]
    (H : ι → ℕ → MvPowerSeries σ k) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (Q : ℕ) (_ : b < Q) (hQ : Q ≠ 0)
      (z : σ → PowerSeries k), (∀ s, constantCoeff (z s) = 0) →
      ∀ r : ι, (∀ d, ∑ i ∈ Finset.range (d + 1), coeff (d - i)
        (MvPowerSeries.subst (fun s => expand Q hQ (z s)) (H r i)) = 0) →
      ∀ i, MvPowerSeries.subst (fun s => expand Q hQ (z s)) (H r i) = 0 := by
  obtain ⟨b, hb, h⟩ := sparse_separation (k := k) H
  refine ⟨b, hb, ?_⟩
  intro Q hlt hQ z hz r he
  have hsubst : MvPowerSeries.HasSubst z :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero hz
  let φ : MvPowerSeries σ k →+* PowerSeries k :=
    (expand Q hQ).toRingHom.comp (MvPowerSeries.substAlgHom hsubst).toRingHom
  have hφ (f : MvPowerSeries σ k) :
      φ f = MvPowerSeries.subst (fun s => expand Q hQ (z s)) f := by
    change expand Q hQ (MvPowerSeries.substAlgHom hsubst f) = _
    rw [MvPowerSeries.substAlgHom_apply]
    exact MvPowerSeries.expand_subst Q hQ hsubst (φ := f)
  simp_rw [← hφ] at he ⊢
  apply h Q hlt φ r _ he
  exact fun i _ hm => coeff_expand_of_not_dvd Q hQ
    (MvPowerSeries.substAlgHom hsubst (H r i)) hm

end Separation

/-! # Separation and its two uses -/

open PowerSeries

namespace OrdinaryML

/-- If all coefficient evaluations vanish, the distinguished variable is free. -/
public theorem evalAt_zero_of_coeff_zero {k σ : Type*} [CommRing k]
    (H : ℕ → MvPowerSeries σ k) (z : σ → PowerSeries k)
    (h : ∀ i, MvPowerSeries.subst z (H i) = 0) (u : PowerSeries k) :
    evalAt u H z = 0 := by
  ext d
  simp [evalAt, h]

/-- Lemma 2.1, including substitution in the distinguished variable. -/
public theorem lemma_2_1_proof {k σ ι : Type*} [CommRing k] [IsNoetherianRing k] [Finite σ] [Finite ι]
    (H : ι → ℕ → MvPowerSeries σ k) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (Q : ℕ) (hQ : Q ≠ 0), b < Q → ∀ w : σ → PowerSeries k,
      (∀ s, PowerSeries.constantCoeff (w s) = 0) → ∀ r : ι,
        evalAt PowerSeries.X (H r) (fun s => PowerSeries.expand Q hQ (w s)) = 0 →
          (∀ i, MvPowerSeries.subst (fun s => PowerSeries.expand Q hQ (w s)) (H r i) = 0) ∧
          ∀ u : PowerSeries k, PowerSeries.constantCoeff u = 0 →
            evalAt u (H r) (fun s => PowerSeries.expand Q hQ (w s)) = 0 := by
  obtain ⟨b, hb, hs⟩ := Separation.formal_separation H
  refine ⟨b, hb, ?_⟩
  intro Q hQ hlt w hw r he
  have h := hs Q hlt hQ w hw r (by
    intro d
    have hh := congrArg (coeff d) he
    rw [evalAt, coeff_mk, map_zero] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro i hi
    rw [coeff_X_pow_mul', ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))])
  exact ⟨h, fun u _ => evalAt_zero_of_coeff_zero _ _ h u⟩

private theorem expand_card_pow {k : Type*} [Field k] [Fintype k]
    (w : PowerSeries k) (m : ℕ) :
    expand (Fintype.card k ^ m) (pow_ne_zero m Fintype.card_ne_zero) w =
      w ^ (Fintype.card k ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ]
    rw [expand_mul _ (pow_ne_zero m Fintype.card_ne_zero) _ Fintype.card_ne_zero,
      FiniteField.PowerSeries.expand_card, map_pow, ih, pow_mul]

/-- For finite tuples of series with zero constant terms, Frobenius preserves and reflects vanishing at every finite level. -/
public theorem sec2_frobenius_persistence_proof {k σ : Type*} [Field k] [Fintype k] [Finite σ]
    (f : MvPowerSeries σ k) (z : σ → PowerSeries k)
    (hz : ∀ s, PowerSeries.constantCoeff (z s) = 0) (m : ℕ) :
    MvPowerSeries.subst (fun s => z s ^ (Fintype.card k ^ m)) f = 0 ↔
      MvPowerSeries.subst z f = 0 := by
  have hs : MvPowerSeries.HasSubst z := MvPowerSeries.hasSubst_of_constantCoeff_zero hz
  have hQ := pow_ne_zero m (Fintype.card_ne_zero (α := k))
  have h : expand (Fintype.card k ^ m) hQ (MvPowerSeries.subst z f) =
      MvPowerSeries.subst (fun s => expand (Fintype.card k ^ m) hQ (z s)) f :=
    MvPowerSeries.expand_subst _ hQ hs (φ := f)
  simp_rw [← expand_card_pow, ← h]
  constructor
  · intro he
    apply PowerSeries.ext
    intro d
    rw [← coeff_expand_mul _ hQ _ d, he, map_zero, map_zero]
  · intro he
    rw [he, map_zero]

/-- At a sufficiently high Frobenius level, vanishing at the uniformizer
forces vanishing after arbitrary further Frobenius shifts of the tuple and
independent substitutions for the uniformizer. -/
private theorem separated_powers {k σ ι : Type*} [Field k] [Fintype k] [Finite σ] [Finite ι]
    (H : ι → ℕ → MvPowerSeries σ k) :
    ∃ c : ℕ, 0 < c ∧ ∀ w : σ → PowerSeries k, (∀ s, constantCoeff (w s) = 0) →
      ∀ z : σ → PowerSeries k, z = (fun s => w s ^ (Fintype.card k ^ c)) →
        (∀ r, evalAt X (H r) z = 0) → ∀ d : ℕ, ∀ u : PowerSeries k,
          ∀ r, evalAt u (H r) (fun s => z s ^ (Fintype.card k ^ d)) = 0 := by
  obtain ⟨b, hb, hs⟩ := lemma_2_1_proof H
  have hlt : b < Fintype.card k ^ b :=
    b.lt_two_pow_self.trans_le (Nat.pow_le_pow_left Fintype.one_lt_card b)
  refine ⟨b, hb, ?_⟩
  intro w hw z hz he d u r
  have hz0 (s : σ) : constantCoeff (z s) = 0 := by
    rw [hz, map_pow, hw, zero_pow (pow_ne_zero b Fintype.card_ne_zero)]
  have hcoeff := hs _ (pow_ne_zero b Fintype.card_ne_zero) hlt w hw r
  simp_rw [expand_card_pow] at hcoeff
  rw [← hz] at hcoeff
  apply evalAt_zero_of_coeff_zero
  intro i
  exact (sec2_frobenius_persistence_proof _ _ hz0 d).mpr ((hcoeff (he r)).1 i)

private theorem forward_mem {V : Type*} [AddCommGroup V] (F : ℤ →+ AddAut V)
    {M : Set V} (hf : Set.MapsTo (F 1) M M) (n : ℕ) {v : V} (hv : v ∈ M) :
    F n v ∈ M := by
  induction n with
  | zero => simpa only [Int.natCast_zero, map_zero, AddAut.zero_apply]
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ) = 1 + n by omega, map_add, AddAut.add_apply]
    exact hf ih

open Topology

/-- Bounded depths. In the chart about a, at finite level m the parameter is
t raised to q^m and the displacement has coordinates Z(v). The local orbit
condition follows on a neighbourhood at level N, including negative powers. -/
public theorem sec4_1_bounded_chart_proof {k σ ι V : Type*} [Field k] [Fintype k]
    [Finite σ] [Finite ι] [AddCommGroup V] [TopologicalSpace V]
    (F : ℤ →+ AddAut V) {M S : Set V} (hf : Set.MapsTo (F 1) M M)
    (N : ℕ) (a : V) (hc : Continuous (F (N : ℤ)))
    (ho : ∀ c : ℕ, {w | w - F (N : ℤ) a ∈ F (c : ℤ) '' M} ∈ 𝓝[M] (F (N : ℤ) a))
    (H : ι → ℕ → MvPowerSeries σ k) (Z : V → σ → PowerSeries k)
    (hz : ∀ v ∈ M, ∀ s, constantCoeff (Z v s) = 0)
    (hs : ∀ v ∈ M, ∀ d : ℕ, Z (F (d : ℤ) v) = fun s => Z v s ^ (Fintype.card k ^ d))
    (he : ∀ v ∈ M, ∀ m : ℕ, a + F (-(N : ℤ) - m) v ∈ S ↔
      ∀ r, evalAt (X ^ (Fintype.card k ^ m)) (H r) (Z v) = 0) :
    {x | ∀ j : ℤ, a + F j (x - a) ∈ S} ∈ 𝓝[{x | x ∈ S ∧ F (N : ℤ) x ∈ M}] a := by
  obtain ⟨c, _, hsep⟩ := separated_powers H
  let E := {x | x ∈ S ∧ F (N : ℤ) x ∈ M}
  have ht := hc.continuousWithinAt.tendsto_nhdsWithin
    (show Set.MapsTo (F (N : ℤ)) E M from fun _ hx => hx.2) (x := a)
  refine Filter.mem_of_superset (Filter.inter_mem (self_mem_nhdsWithin (s := E)) (ht (ho c))) ?_
  intro x hx j
  have hm : F (N : ℤ) (x - a) ∈ F (c : ℤ) '' M := by
    rw [map_sub]
    exact hx.2
  obtain ⟨w, hw, hwx⟩ := hm
  have hv : F (N : ℤ) (x - a) ∈ M := hwx ▸ forward_mem F hf c hw
  have h0 := (he _ hv 0).mp (by
    rw [Int.natCast_zero, sub_zero, map_neg, AddAut.neg_apply_self, add_sub_cancel]
    exact hx.1.1)
  simp only [pow_zero, pow_one] at h0
  have hcoord := hs w hw c
  rw [hwx] at hcoord
  let d := j.toNat
  let m := (-j).toNat
  have hmem := (he _ (forward_mem F hf d hv) m).mpr (by
    rw [hs _ hv d]
    exact hsep _ (hz w hw) _ hcoord h0 d _)
  rw [← AddAut.add_apply, ← map_add, ← AddAut.add_apply, ← map_add,
    show -(N : ℤ) - m + d + N = j by dsimp [m, d]; omega] at hmem
  exact hmem

/-- Unbounded depths. Fix y and use equations H in the parameter of y.
The tuple Z(n,v) contains the old coefficient parameter t raised to q^n
and the coordinates of the remainder v. The chart hypotheses express
membership at zero and at ordinary finite levels. They imply a single
depth threshold for all remainders and both directions of the orbit. -/
public theorem sec4_2_unbounded_chart_proof {k σ ι V : Type*} [Field k] [Fintype k]
    [Finite σ] [Finite ι] [AddCommGroup V]
    (F : ℤ →+ AddAut V) {M S : Set V} (hf : Set.MapsTo (F 1) M M)
    (y : V) (H : ι → ℕ → MvPowerSeries σ k) (Z : ℕ → V → σ → PowerSeries k)
    (hz : ∀ n, ∀ v ∈ M, ∀ s, constantCoeff (Z n v s) = 0)
    (hs : ∀ n, ∀ v ∈ M, ∀ d : ℕ,
      Z (n + d) (F (d : ℤ) v) = fun s => Z n v s ^ (Fintype.card k ^ d))
    (he₀ : ∀ n : ℕ, ∀ v ∈ M, F (-(n : ℤ)) v ∈ S ↔ ∀ r, evalAt 0 (H r) (Z n v) = 0)
    (he : ∀ n : ℕ, ∀ v ∈ M, ∀ m : ℕ,
      F (-(n : ℤ)) v + F ((m : ℤ) - n) y ∈ S ↔
      ∀ r, evalAt (X ^ (Fintype.card k ^ m)) (H r) (Z n v) = 0) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, c ≤ n → ∀ x ∈ S,
      F (n : ℤ) x - y ∈ F (c : ℤ) '' M → x - F (-(n : ℤ)) y ∈ S ∧
        ∀ j : ℤ, x - F (-(n : ℤ)) y + F j y ∈ S := by
  obtain ⟨c, hc, hsep⟩ := separated_powers H
  refine ⟨c, hc, ?_⟩
  intro n hn x hx hm
  obtain ⟨w, hw, hwx⟩ := hm
  have hv : F (n : ℤ) x - y ∈ M := hwx ▸ forward_mem F hf c hw
  have hu : F (-(n : ℤ)) (F n x - y) = x - F (-(n : ℤ)) y := by
    rw [map_sub, map_neg, AddAut.neg_apply_self]
  have h0 := (he n _ hv 0).mp (by
    rw [hu, Int.natCast_zero, zero_sub, sub_add_cancel]
    exact hx)
  simp only [pow_zero, pow_one] at h0
  have hcoord := hs (n - c) w hw c
  rw [Nat.sub_add_cancel hn, hwx] at hcoord
  have hfree := hsep _ (hz (n - c) w hw) _ hcoord h0
  rw [← hu]
  constructor
  · apply (he₀ _ _ hv).mpr
    simpa only [pow_zero, pow_one] using hfree 0 0
  · intro j
    let d := (-(j + n)).toNat
    let m := (j + n).toNat
    have hmem := (he (n + d) _ (forward_mem F hf d hv) m).mpr (by
      rw [hs _ _ hv d]
      exact hfree d _)
    rw [← AddAut.add_apply, ← map_add, show -(↑(n + d : ℕ) : ℤ) + d = -↑n by omega,
      show (m : ℤ) - ↑(n + d : ℕ) = j by dsimp [m, d]; omega] at hmem
    exact hmem

end OrdinaryML
