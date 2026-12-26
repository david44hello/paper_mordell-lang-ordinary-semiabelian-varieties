-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import OrdinaryML.Honest.Specialization
public import OrdinaryML.Honest.EtaleLift

/-! # The spread and its generic arc in the proof of Proposition 6.1 -/
@[expose] public section
open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace OrdinaryML.Honest

/-- Common affine chart and the field embedding at its generic point. -/
structure Spread (p : ℕ) {L : Type} [Field L] (K : Subfield L) where
  k : Type
  [field : Field k]
  [fintype : Fintype k]
  [char : CharP k p]
  [top : TopologicalSpace k]
  [disc : DiscreteTopology k]
  patch : SmoothChart k
  base : K →+* FractionRing patch.A

attribute [instance] Spread.field Spread.fintype Spread.char Spread.top Spread.disc

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [CharP L p]
  {K : Subfield L}

/-- A section of the base through the prescribed closed point whose generic
point maps to the generic point, together with the extension to the perfect closure. -/
structure Arc (S : Spread p K) where
  ρ : S.patch.A →+* PowerSeries S.k
  generic : Function.Injective ρ
  closedPoint : ∀ x, PowerSeries.constantCoeff (ρ x) = S.patch.point x
  e : perfSub K →+* LocalKbar S.k
  extendsBase : ∀ a : K, e (algebraMap K (perfectClosure K L) a) =
    ιK p S.k 0 (S.patch.onFractions generic (S.base a))
  finiteLevel : ∀ x, e x ∈ KInf p S.k

/-- Choosing algebraically independent coordinates is the only input to
the lifting construction. -/
theorem Spread.arc (S : Spread p K)
    (h : ∃ b : Fin S.patch.d → PowerSeries S.k,
      (∀ i, PowerSeries.constantCoeff (b i) = S.patch.a i) ∧ AlgebraicIndependent S.k b) :
    Nonempty (Arc S) := by
  obtain ⟨b, hb, hi⟩ := h
  obtain ⟨ρ, hinj, hpoint⟩ := S.patch.lift b hb hi
  obtain ⟨e, he, hlev⟩ := extend_perfect p K ((S.patch.onFractions hinj).comp S.base)
  exact ⟨⟨ρ, hinj, hpoint, e, he, hlev⟩⟩

/-- One chosen generic arc through the specified point. The construction
uses the independent lifts above and makes no assumption on other arcs. -/
noncomputable def Spread.chosen (U : Spread p K) : Arc U :=
  Classical.choice (U.arc (exists_independent_series U.patch.a))

end OrdinaryML.Honest
