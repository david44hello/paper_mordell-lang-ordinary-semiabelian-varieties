-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.LocalSpread

/-! # An affine ring of definition and a finite closed point -/
@[expose] public section
namespace OrdinaryML.Honest

/-- An integral affine model of a finitely generated overfield of K in L. -/
structure FunctionRing (p : ℕ) [Fact p.Prime] {L : Type} [Field L] (K : Subfield L) where
  B : Type
  [ring : CommRing B]
  [domain : IsDomain B]
  [alg : Algebra (ZMod p) B]
  [ft : Algebra.FiniteType (ZMod p) B]
  j : B →+* L
  inj : Function.Injective j
  base : K →+* FractionRing B
  compatible : ∀ x : K, IsFractionRing.lift inj (base x) = x.val

attribute [instance] FunctionRing.ring FunctionRing.domain FunctionRing.alg FunctionRing.ft

namespace FunctionRing
variable (p : ℕ) [Fact p.Prime] {L : Type} [Field L] [CharP L p] {K : Subfield L}

/-- Adjoin the generators of K and a further finite set of coefficients
to the prime field, before taking a fraction field. -/
noncomputable def adjoin (h : SubfieldFG K) (t : Finset L) : FunctionRing p K := by
  classical
  letI := zmodAlg p L
  let s := h.choose
  let R := Algebra.adjoin (ZMod p) (↑(s ∪ t) : Set L)
  let j := R.val.toRingHom
  have hi : Function.Injective j := Subtype.val_injective
  let f : FractionRing R →+* L := IsFractionRing.lift hi
  have hK : K ≤ f.fieldRange := by
    have hs : Subfield.closure (s : Set L) = K := h.choose_spec
    rw [← hs, Subfield.closure_le]
    intro x hx
    let y : R := ⟨x, Algebra.subset_adjoin (Finset.mem_union_left t hx)⟩
    exact RingHom.mem_fieldRange.mpr ⟨algebraMap R (FractionRing R) y,
      IsFractionRing.lift_algebraMap hi y⟩
  exact { B := R
          j := j
          inj := hi
          base := f.rangeRestrictFieldEquiv.symm.toRingHom.comp (Subfield.inclusion hK)
          compatible := fun x => f.rangeRestrictFieldEquiv_apply_symm_apply
            (Subfield.inclusion hK x) }

variable {p}

omit [CharP L p] in
theorem closedPoint (U : FunctionRing p K) (b : U.B) (hb : b ≠ 0) :
    ∃ m : Ideal U.B, m.IsMaximal ∧ b ∉ m ∧ Finite (U.B ⧸ m) := by
  have hJ : IsJacobsonRing U.B := isJacobsonRing_of_finiteType (A := ZMod p)
  have h := isJacobsonRing_iff_prime_eq.mp hJ ⊥ inferInstance
  obtain ⟨m, ⟨-, hm⟩, hn⟩ := Ideal.eq_jacobson_iff_notMem.mp h b hb
  let _ := Ideal.Quotient.field m
  let _ := finite_of_finite_type_of_isJacobsonRing (ZMod p) (U.B ⧸ m)
  exact ⟨m, hm, hn, Module.finite_of_finite (ZMod p)⟩

/-- An étale chart on a principal open through the indicated closed
point, allowing extension of constants to its residue field. -/
structure Neighborhood (U : FunctionRing p K) (m : Ideal U.B) (b : U.B) where
  k : Type
  [field : Field k]
  [fintype : Fintype k]
  [char : CharP k p]
  [top : TopologicalSpace k]
  [disc : DiscreteTopology k]
  patch : SmoothChart k
  map : U.B →+* patch.A
  inj : Function.Injective map
  fibre : RingHom.ker (patch.point.comp map) = m
  invert : IsUnit (map b)

attribute [instance] Neighborhood.field Neighborhood.fintype Neighborhood.char
  Neighborhood.top Neighborhood.disc

/-- Generic smoothness over a perfect field and étale coordinates on
the smooth locus [Stacks, Tag 054L]. This concerns the affine ring alone. -/
structure SmoothLocus (U : FunctionRing p K) where
  a : U.B
  nonzero : a ≠ 0
  etale : ∀ m : Ideal U.B, m.IsMaximal → Finite (U.B ⧸ m) → a ∉ m →
    ∀ b : U.B, b ∉ m → Nonempty (Neighborhood U m b)

end FunctionRing
end OrdinaryML.Honest
