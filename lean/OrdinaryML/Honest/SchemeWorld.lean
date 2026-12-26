-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.SpreadInputs
public import OrdinaryML.Honest.Arithmetic
public import OrdinaryML.Honest.EtaleLift
public import OrdinaryML.Honest.CriterionTransfer
public import OrdinaryML.Honest.FibreComparison
public import OrdinaryML.Honest.LocalScheme
public import OrdinaryML.Proofs.TheoremA
public import OrdinaryML.Proofs.Prop61
public import OrdinaryML.Proofs.Stage2

/-!
# Honest Scheme-Theoretic Proposition 6.1 & Theorem A (`thm:A`)

Proves `HonestCitedLocal.local_embedding`, `prop_6_1_honest`, and `theorem_A_honest`, wiring the
§6 local step directly through `ConstantFormalChart.toLocalModel` and the underlying proof of Theorem B.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
open Topology Polynomial

namespace OrdinaryML.Honest

section TheoremAHonest

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]

set_option maxHeartbeats 1200000 in
/-- The one-place deduction constructs the spread, the field maps,
the transport of points and the formal chart from the individual
models and the stated geometric comparison inputs. -/
theorem HonestCitedLocal.local_embedding {F : SemiabelianFoundations p L}
    {D : Descent L} (hloc : HonestCitedLocal p L F D) :
    ∀ K, SubfieldFG K → (K : Set L).Infinite → ∀ (A C : SemiabelianVariety L),
      (F.toSAWorld p L).IsOrdinary A → (F.toSAWorld p L).IsConstant C →
      (D.model (F.prod A C)).D ≤ K →
      ∀ S : Finset ((D.model (F.prod A C)).rational (perfSub K)),
      ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : CharP k p) (_ : TopologicalSpace k)
        (_ : DiscreteTopology k) (E : Type) (_ : AddCommGroup E) (_ : TopologicalSpace E)
        (special : Set E → Prop) (Λ : LocalModel p k E)
        (ψ : (D.model (F.prod A C)).rational (perfSub K) →+ E) (Int : AddSubgroup E)
        (R : Type) (_ : AddCommGroup R) (_ : Finite R) (red : Int →+ R)
        (bc : Set ((F.toSAWorld p L).Pt (F.prod A C)) → Set E),
        InvariantCriterion E special ∧
        (∃ P : ℤ[X], P.Monic ∧
          (∀ ζ : ℂ, Polynomial.aeval ζ P = 0 →
            ‖ζ‖ = (Fintype.card k : ℝ) ∨ ‖ζ‖ ^ 2 = (Fintype.card k : ℝ)) ∧
          Polynomial.aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0) ∧
        (∀ x : Λ.FP, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0) ∧
        Function.Injective ψ ∧ (∀ s ∈ S, ψ s ∈ Int) ∧
        (∀ x n, n ≠ (0 : ℤ) → ψ (n • x) ∈ Int → ψ x ∈ Int) ∧
        (∀ y : Int, red y = 0 ↔ (y : E) ∈ Set.range Λ.emb) ∧
        ∀ (X : Set (SemiabelianVariety.RationalPoints (F.prod A C))),
          X ∈ (D.model (F.prod A C)).closedOver K → IsClosed (bc X) ∧
          (IsIrreducible X → IsIrreducible (bc X)) ∧
          (∀ x : (D.model (F.prod A C)).rational (perfSub K),
            ψ x ∈ bc X ↔ (x.1 : SemiabelianVariety.RationalPoints (F.prod A C)) ∈ X) ∧
          (∀ T : Set ((D.model (F.prod A C)).rational (perfSub K)),
            ((fun x : (D.model (F.prod A C)).rational (perfSub K) => (x.1 : SemiabelianVariety.RationalPoints (F.prod A C))) '' T) ⊆ X →
            X ⊆ closure ((fun x : (D.model (F.prod A C)).rational (perfSub K) => (x.1 : SemiabelianVariety.RationalPoints (F.prod A C))) '' T) →
            bc X ⊆ closure (ψ '' T)) ∧
          (IsIrreducible X → special (bc X) → (F.toSAWorld p L).IsZSpecial X) := by
  intro K hK hKi A C hA hC hdef S
  obtain ⟨q⟩ := hloc.spread K hK hKi A C
    ((SemiabelianVariety.isOrdinary_iff p L F A).mpr hA) hC hdef S
  obtain ⟨w⟩ := hloc.points q
  obtain ⟨T⟩ := hloc.completion w q.specialOrdinary
  obtain ⟨g⟩ := hloc.geometry w
  refine ⟨q.k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    SemiabelianVariety.RationalPoints (w.B.prod w.N.G w.R.G), inferInstance, inferInstance,
    ZImage p g.quotients, T.chart.toLocalModel,
    w.ψ, PairReduction.integral w.B w.N.I w.R.I,
    w.N.I.residue × w.R.I.residue, inferInstance, inferInstance,
    PairReduction.red w.B w.N.I w.R.I, g.bc, g.criterion, T.frobenius, T.torsionFree,
    w.injective, w.integral_sections, ?_, T.reduction,
    fun X hX => ⟨g.isClosed_bc X hX, g.isIrreducible_bc X hX, g.mem_bc_iff X hX,
      g.density X hX, fun hi hsp => ?_⟩⟩
  · intro x n hn hx
    obtain ⟨ha, hc⟩ := w.rationalPoints x
    apply PairReduction.division w.B w.N.I w.R.I ha hc hn
    exact (congrArg (fun y => y ∈ PairReduction.integral w.B w.N.I w.R.I)
      (map_zsmul w.ψ n x)).mp hx
  · obtain ⟨U₀⟩ := g.comparison X hX hi
    exact U₀.transfer hsp

/-- **PROPOSITION 6.1 (`prop:perf`, Honest Scheme-Level Formulation wired through `ConstantFormalChart`):**
Given F, hW, D and hloc, take the chosen model with base inside a finitely generated K₀,
a closed irreducible X defined over K₀ on that model, and a finite-rank
subgroup over the perfect closure meeting X densely. For a group in the
stated isogeny class, X is special in the full inverse-image sense. -/
theorem prop_6_1_honest
    (F : SemiabelianFoundations p L)
    (hW : (F.toSAWorld p L).Cited)
    (D : Descent L)
    (hloc : HonestCitedLocal p L F D)
    (G : SemiabelianVariety L)
    (hG : SemiabelianVariety.InClass p G)
    (K₀ : Subfield L) (hK₀ : SubfieldFG K₀) (hGK : (D.model G).D ≤ K₀)
    (Γ : AddSubgroup (SemiabelianVariety.RationalPoints G)) (hΓ : FiniteRank Γ)
    (hΓK : Γ ≤ (D.model G).rational (perfSub K₀))
    (X : Set (SemiabelianVariety.RationalPoints G)) (hX : X ∈ (D.model G).closedOver K₀)
    (hXi : IsIrreducible X) (hd : X ⊆ closure (X ∩ Γ)) :
    SemiabelianVariety.IsSpecial p X :=
  OrdinaryML.prop_6_1_via_criterion (F.toSAWorld p L) hW (D.arithmetic p F) hloc.local_embedding
    G (hG.toSAWorld p L F) K₀ hK₀ hGK Γ hΓ hΓK X hX hXi hd

/-- **THEOREM A (`thm:A`, Honest Scheme-Level Formulation wired through `ConstantFormalChart`):**
Let `L` be an algebraically closed field of characteristic `p > 0`, let `G : SemiabelianVariety L`
be a genuine Mathlib semiabelian variety over `L` in `SemiabelianVariety.InClass p G`
(presentation-independent: isogenous from a product of an ordinary semiabelian variety and a
constant semiabelian variety over `𝔽̄_p`), let `Γ ≤ G(L)` have finite rank
(`dim_ℚ (Γ ⊗_ℤ ℚ) < ∞`), and let `X ⊆ G(L)` be an irreducible Zariski-closed subset with `X ∩ Γ`
Zariski dense in `X`.
Then `X` is special (`SemiabelianVariety.IsSpecial p X`): there exist `a ∈ G(L)`, a semiabelian
subvariety `j : H ↪ G` (closed immersion), a surjective homomorphism `π : H ⟶ H₀` onto a constant
semiabelian variety `H₀`, and a constant closed subvariety `X₀ ⊆ H₀` such that
`X = a + j(π⁻¹(X₀))`.

With `HonestCitedLocal`, the local step uses the chart, formal equations and the underlying proof of Theorem B.
Global geometric, arithmetic, and published inputs (`F`, `hW`, `D`, `hloc`, `h7`, `hg`) are
passed explicitly as hypotheses; strictly Lean's 3 standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). -/
theorem theorem_A_honest
    (F : SemiabelianFoundations p L)
    (hW : (F.toSAWorld p L).Cited)
    (D : Descent L)
    (hloc : HonestCitedLocal p L F D)
    (h7 : (F.toSAWorld p L).CitedSec7 (D.arithmetic p F))
    (hg : (F.toSAWorld p L).GeomSec7)
    (G : SemiabelianVariety L)
    (hG : SemiabelianVariety.InClass p G)
    (Γ : AddSubgroup (SemiabelianVariety.RationalPoints G)) (hΓ : FiniteRank Γ)
    (X : Set (SemiabelianVariety.RationalPoints G)) (hX : IsClosed X)
    (hXi : IsIrreducible X) (hd : X ⊆ closure (X ∩ Γ)) :
    SemiabelianVariety.IsSpecial p X :=
  OrdinaryML.theorem_A_of_prop61 (F.toSAWorld p L) hW (D.arithmetic p F)
    (fun G' hG' K₀ hK₀ hGK Γ' hΓ' hΓK X' hX' hXi' hd' =>
      OrdinaryML.prop_6_1_via_criterion (F.toSAWorld p L) hW (D.arithmetic p F) hloc.local_embedding
        G' hG' K₀ hK₀ hGK Γ' hΓ' hΓK X' hX' hXi' hd')
    h7 hg G (hG.toSAWorld p L F) Γ hΓ X hX hXi hd

end TheoremAHonest

end OrdinaryML.Honest
