-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Set.Countable

/-!
# Algebraic Independence in Formal Power Series Fibres (§6.1)

Constructs `d` formal power series in `k⟦X⟧` over a finite field `k` with prescribed constant
coefficients `a : Fin d → k` that are algebraically independent over `k`.
-/

@[expose] public section

namespace OrdinaryML.Honest

section IndependentSeries

/-- Embed subsets of `ℕ` into the fibre of `PowerSeries.constantCoeff` over `c : k` by setting
coefficient `0` to `c` and coefficient `m + 1` to `1` if `m ∈ s` and `0` otherwise. -/
noncomputable def binaryFibreSeries {k : Type} [Field k] (c : k) (s : Set ℕ) : PowerSeries k :=
  open scoped Classical in
  PowerSeries.mk fun n =>
    match n with
    | 0 => c
    | m + 1 => if m ∈ s then 1 else 0

@[simp]
lemma constantCoeff_binaryFibreSeries {k : Type} [Field k] (c : k) (s : Set ℕ) :
    PowerSeries.constantCoeff (binaryFibreSeries c s) = c := by
  simp [binaryFibreSeries]

lemma binaryFibreSeries_injective {k : Type} [Field k] (c : k) :
    Function.Injective (binaryFibreSeries c) := by
  classical
  intro s t h
  ext m
  have hm : (if m ∈ s then (1 : k) else 0) = (if m ∈ t then (1 : k) else 0) := by
    simpa [binaryFibreSeries] using congrArg (PowerSeries.coeff (m + 1)) h
  by_cases hs : m ∈ s <;> by_cases ht : m ∈ t
  · simp [hs, ht]
  · simp [hs, ht] at hm
  · simp [hs, ht] at hm
  · simp [hs, ht]

/-- Over a countable subalgebra `S` of an integral domain `A`, the set of elements of `A` that are
algebraic over `S` is countable. -/
lemma countable_isAlgebraic_of_countable {k A : Type} [CommRing k] [CommRing A] [IsDomain A]
    [Algebra k A] (S : Subalgebra k A) [Countable S] :
    ({ x : A | IsAlgebraic S x } : Set A).Countable := by
  classical
  have : Countable (Polynomial S) :=
    Countable.of_equiv _ (Polynomial.toFinsuppIso S).symm.toEquiv
  let rootsOf (p : Polynomial S) : Set A :=
    if p = 0 then ∅ else { x : A | Polynomial.aeval x p = 0 }
  have hroots : ∀ p : Polynomial S, (rootsOf p).Countable := by
    intro p
    dsimp only [rootsOf]
    split_ifs with hp
    · exact Set.countable_empty
    · have hinj : Function.Injective (algebraMap S A) := fun _ _ h => Subtype.ext h
      have hmap : Polynomial.map (algebraMap S A) p ≠ 0 :=
        (Polynomial.map_ne_zero_iff hinj).mpr hp
      have heq : { x : A | Polynomial.aeval x p = 0 } =
          { x : A | (Polynomial.map (algebraMap S A) p).IsRoot x } := by
        ext x
        simp [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map]
      rw [heq]
      exact (Polynomial.finite_setOfPred_isRoot hmap).countable
  refine (Set.countable_iUnion hroots).mono ?_
  rintro x ⟨p, hp, hpx⟩
  refine Set.mem_iUnion.mpr ⟨p, ?_⟩
  simp [rootsOf, hp, hpx]

/-- In any constant-coefficient fibre of `PowerSeries k` over a finite field `k`, there exists a
formal power series transcendental over a given countable subalgebra `S`. -/
lemma exists_transcendental_in_fibre {k : Type} [Field k] (S : Subalgebra k (PowerSeries k))
    [Countable S] (c : k) :
    ∃ y : PowerSeries k, PowerSeries.constantCoeff y = c ∧ Transcendental S y := by
  have hAlg : ({ x : PowerSeries k | IsAlgebraic S x } : Set (PowerSeries k)).Countable :=
    countable_isAlgebraic_of_countable S
  have hex : ∃ s : Set ℕ, binaryFibreSeries c s ∉ { x : PowerSeries k | IsAlgebraic S x } := by
    by_contra! hall
    have : Countable { x : PowerSeries k | IsAlgebraic S x } := hAlg
    let g : Set ℕ → { x : PowerSeries k | IsAlgebraic S x } :=
      fun s => ⟨binaryFibreSeries c s, hall s⟩
    have hg : Function.Injective g :=
      fun s t h => binaryFibreSeries_injective c (congrArg Subtype.val h)
    have : Countable (Set ℕ) := hg.countable
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set ℕ)
    exact Function.cantor_injective f hf
  obtain ⟨s, hs⟩ := hex
  exact ⟨binaryFibreSeries c s, constantCoeff_binaryFibreSeries c s, hs⟩

/-- Given any tuple `a : Fin d → k` over a finite field `k`, there exist `d` formal power series
`b : Fin d → PowerSeries k` with constant coefficients `a` that are algebraically independent
over `k`. -/
theorem exists_independent_series {k : Type} [Field k] [Fintype k] {d : ℕ} (a : Fin d → k) :
    ∃ b : Fin d → PowerSeries k,
      (∀ i, PowerSeries.constantCoeff (b i) = a i) ∧ AlgebraicIndependent k b := by
  induction d with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    rw [algebraicIndependent_empty_type_iff]
    exact PowerSeries.C_injective
  | succ d ih =>
    obtain ⟨b, hb_const, hb_ind⟩ := ih (fun j : Fin d => a j.succ)
    let S : Subalgebra k (PowerSeries k) := Algebra.adjoin k (Set.range b)
    let φ : MvPolynomial (Fin d) k →ₐ[k] PowerSeries k := MvPolynomial.aeval b
    have hS_set : (S : Set (PowerSeries k)) = Set.range φ := by
      dsimp only [S, φ]
      rw [Algebra.adjoin_range_eq_range_aeval]
      ext x
      rfl
    have hS_count : (S : Set (PowerSeries k)).Countable := by
      rw [hS_set]
      exact Set.countable_range φ
    have : Countable S := hS_count
    obtain ⟨y, hy_const, hy_trans⟩ := exists_transcendental_in_fibre S (a 0)
    refine ⟨Fin.cons y b, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hy_const
      · intro j
        simpa using hb_const j
    · have hopt : AlgebraicIndependent k (fun o : Option (Fin d) => o.elim y b) :=
        AlgebraicIndependent.option_iff.mpr ⟨hb_ind, hy_trans⟩
      have heq : Fin.cons y b = (fun o : Option (Fin d) => o.elim y b) ∘ finSuccEquiv d := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp
      rw [heq]
      exact (algebraicIndependent_equiv (finSuccEquiv d)).mpr hopt

end IndependentSeries

end OrdinaryML.Honest
