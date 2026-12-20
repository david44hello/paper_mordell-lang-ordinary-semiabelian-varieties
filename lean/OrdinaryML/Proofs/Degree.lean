-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Data.Set.Card

open IntermediateField

namespace OrdinaryML

/-- Count the roots of the separable minimal polynomial in the algebraic closure.
Normality realizes each such root as a conjugate under an automorphism. -/
public theorem sec7_1_perfect_degree_proof {K L : Type*} [Field K] [PerfectField K] [Field L] [Algebra K L]
    [IsAlgClosure K L] (x : L) (b : ℕ)
    (hb : (Set.range fun σ : L ≃ₐ[K] L => σ x).encard ≤ b) :
    Module.finrank K K⟮x⟯ ≤ b := by
  have hsep : IsSeparable K x := Algebra.IsSeparable.isSeparable K x
  have hs : (minpoly K x).rootSet L ⊆ Set.range (fun σ : L ≃ₐ[K] L => σ x) := by
    intro y hy
    exact ((isConjRoot_iff_mem_minpoly_rootSet hsep.isIntegral).mpr hy).symm.exists_algEquiv
  have hle := (Set.encard_mono hs).trans hb
  have hcard : Fintype.card ((minpoly K x).rootSet L) = (minpoly K x).natDegree :=
    Polynomial.card_rootSet_eq_natDegree hsep ((IsAlgClosure.isAlgClosed K).splits _)
  rw [← Set.coe_fintypeCard, hcard] at hle
  rw [IntermediateField.adjoin.finrank hsep.isIntegral]
  exact_mod_cast hle

end OrdinaryML
