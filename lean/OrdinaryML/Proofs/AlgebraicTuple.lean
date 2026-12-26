-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.Data.Set.Card

/-! # Algebraic tuples in an arbitrary algebraically closed field

A transcendence basis of the ambient field over the base remains a
transcendence basis over either image of an algebraic extension. Match
the two polynomial algebras first, and then their algebraic closures.
-/

open IntermediateField Set
open scoped ENat

namespace OrdinaryML

private theorem match_bases {E L M ι : Type*} [Field E] [Field L] [Field M]
    [Algebra E L] [Algebra E M] [IsAlgClosed L] [IsAlgClosed M]
    (v : ι → L) (w : ι → M) (hv : IsTranscendenceBasis E v)
    (hw : IsTranscendenceBasis E w) : Nonempty (L ≃ₐ[E] M) := by
  let S := Algebra.adjoin E (range v)
  let R := Algebra.adjoin E (range w)
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let e : S ≃ₐ[E] R := hv.1.aevalEquiv.symm.trans hw.1.aevalEquiv
  refine ⟨{ IsAlgClosure.equivOfEquiv L M e.toRingEquiv with commutes' := ?_ }⟩
  intro x
  rw [IsScalarTower.algebraMap_apply E S L, IsScalarTower.algebraMap_apply E R M]
  exact (IsAlgClosure.equivOfEquiv_algebraMap L M e.toRingEquiv _).trans
    (congrArg (algebraMap R M) (e.commutes x))

private theorem extend_algebraic {K E L M ι : Type*} [Field K] [Field E] [Field L] [Field M]
    [Algebra K E] [Algebra K L] [Algebra K M] [Algebra.IsAlgebraic K E]
    [IsAlgClosed L] [IsAlgClosed M] (e : E →ₐ[K] L) (f : E →ₐ[K] M)
    (v : ι → L) (w : ι → M) (hv : IsTranscendenceBasis K v)
    (hw : IsTranscendenceBasis K w) : ∃ σ : L ≃ₐ[K] M, ∀ x, σ (e x) = f x := by
  let _ := e.toRingHom.toAlgebra
  let _ := f.toRingHom.toAlgebra
  let _ : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun y => (e.commutes y).symm
  let _ : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun y => (f.commutes y).symm
  obtain ⟨σ⟩ := match_bases (E := E) v w
    ((Algebra.IsAlgebraic.isTranscendenceBasis_iff K E).mp hv)
    ((Algebra.IsAlgebraic.isTranscendenceBasis_iff K E).mp hw)
  exact ⟨σ.restrictScalars K, fun x => σ.commutes x⟩

/-- The degree of a finite algebraic coordinate tuple over a perfect field
is at most the number of conjugate tuples, even in a transcendental
algebraically closed overfield. -/
public theorem tuple_degree_le_orbit {K L ι : Type*} [Field K] [PerfectField K] [Field L]
    [IsAlgClosed L] [Algebra K L] [Finite ι] (x : ι → L)
    (hx : ∀ i, IsAlgebraic K (x i)) :
    (Module.finrank K (IntermediateField.adjoin K (range x)) : ℕ∞) ≤
      (range fun σ : L ≃ₐ[K] L => fun i => σ (x i)).encard := by
  let E := IntermediateField.adjoin K (range x)
  let _ : Finite (range x) := (finite_range x).to_subtype
  let _ : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact (hx i).isIntegral)
  let v : ι → E := fun i => ⟨x i, subset_adjoin K _ (mem_range_self i)⟩
  let ev : (E →ₐ[K] L) → ι → L := fun φ i => φ (v i)
  have hi : Function.Injective ev := by
    intro φ ψ he
    apply adjoin_algHom_ext K
    rintro _ ⟨i, rfl⟩
    exact congrFun he i
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have hsub : range ev ⊆ range (fun σ : L ≃ₐ[K] L => fun i => σ (x i)) := by
    rintro _ ⟨φ, rfl⟩
    obtain ⟨σ, hσ⟩ := extend_algebraic E.val φ _ _ hs hs
    exact ⟨σ, funext fun i => hσ (v i)⟩
  have h := Set.encard_mono hsub
  rw [hi.encard_range, ENat.card_eq_coe_fintype_card, AlgHom.card] at h
  exact h

/-- An equivariant coordinate map sends the orbit of the point onto
the orbit of its tuple. This direction does not require injectivity. -/
public theorem tuple_degree_le_point_orbit {K L ι D : Type*} [Field K] [PerfectField K] [Field L]
    [IsAlgClosed L] [Algebra K L] [Finite ι] (x : D) (coords : D → ι → L)
    (act : (L ≃ₐ[K] L) → D → D) (hx : ∀ i, IsAlgebraic K (coords x i))
    (hact : ∀ σ i, coords (act σ x) i = σ (coords x i)) :
    (Module.finrank K (IntermediateField.adjoin K (range (coords x))) : ℕ∞) ≤
      (range fun σ => act σ x).encard := by
  refine (tuple_degree_le_orbit (coords x) hx).trans
    ((encard_mono ?_).trans (encard_image_le coords _))
  rintro _ ⟨σ, rfl⟩
  exact ⟨act σ x, mem_range_self σ, funext (hact σ)⟩

end OrdinaryML
