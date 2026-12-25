-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.WorldDefs
public import OrdinaryML.Honest.LocalScheme
public import OrdinaryML.Proofs.TheoremA
public import OrdinaryML.Proofs.Prop61
public import OrdinaryML.Proofs.Stage2

/-!
# Honest Scheme-Theoretic Proposition 6.1 & Theorem A (`thm:A`)

Proves `HonestCitedLocal.local_embedding`, `prop_6_1_honest`, and `theorem_A_honest`, wiring the
§6 local step directly through `ConstantFormalChart.toLocalModel` and `theorem_B_honest`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
open Topology Polynomial

namespace OrdinaryML.Honest

section TheoremAHonest

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]

/-- Derive the local embedding for Proposition 6.1 directly from `HonestCitedLocal`, supplying
`w.chart.toLocalModel` (the concrete `FormalGroupLaw` / `PadicAction` / `formal_equations_of_closed`
local model) rather than an abstract `LocalModel`. -/
theorem HonestCitedLocal.local_embedding {F : SemiabelianFoundations p L}
    {Ar : (F.toSAWorld p L).Arith} (hloc : HonestCitedLocal p L F Ar) :
    ∀ K, SubfieldFG K → (K : Set L).Infinite → ∀ (A C : SemiabelianVariety L),
      (F.toSAWorld p L).IsOrdinary A → (F.toSAWorld p L).IsConstant C →
      Ar.DefOver K (F.prod A C) →
      ∀ S : Finset (Ar.Rat (perfSub K) (F.prod A C)),
      ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : CharP k p) (_ : TopologicalSpace k)
        (_ : DiscreteTopology k) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharP Ω p)
        (W' : SAWorld.{1} p Ω) (G' : W'.Obj) (Λ : LocalModel p k (W'.Pt G'))
        (ψ : Ar.Rat (perfSub K) (F.prod A C) →+ W'.Pt G') (Int : AddSubgroup (W'.Pt G'))
        (R : Type) (_ : AddCommGroup R) (_ : Finite R) (red : Int →+ R)
        (bc : Set ((F.toSAWorld p L).Pt (F.prod A C)) → Set (W'.Pt G')),
        W'.Cited ∧
        (∃ P : ℤ[X], P.Monic ∧
          (∀ ζ : ℂ, Polynomial.aeval ζ P = 0 →
            ‖ζ‖ = (Fintype.card k : ℝ) ∨ ‖ζ‖ ^ 2 = (Fintype.card k : ℝ)) ∧
          Polynomial.aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0) ∧
        (∀ x : Λ.FP, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0) ∧
        Function.Injective ψ ∧ (∀ s ∈ S, ψ s ∈ Int) ∧
        (∀ x n, n ≠ (0 : ℤ) → ψ (n • x) ∈ Int → ψ x ∈ Int) ∧
        (∀ y : Int, red y = 0 ↔ (y : W'.Pt G') ∈ Set.range Λ.emb) ∧
        ∀ (X : Set (SemiabelianVariety.RationalPoints (F.prod A C))),
          X ∈ Ar.ClosedOver K (F.prod A C) → IsClosed (bc X) ∧
          (IsIrreducible X → IsIrreducible (bc X)) ∧
          (∀ x : Ar.Rat (perfSub K) (F.prod A C),
            ψ x ∈ bc X ↔ (x.1 : SemiabelianVariety.RationalPoints (F.prod A C)) ∈ X) ∧
          (∀ T : Set (Ar.Rat (perfSub K) (F.prod A C)),
            ((fun x : Ar.Rat (perfSub K) (F.prod A C) => (x.1 : SemiabelianVariety.RationalPoints (F.prod A C))) '' T) ⊆ X →
            X ⊆ closure ((fun x : Ar.Rat (perfSub K) (F.prod A C) => (x.1 : SemiabelianVariety.RationalPoints (F.prod A C))) '' T) →
            bc X ⊆ closure (ψ '' T)) ∧
          (IsIrreducible X → W'.IsZSpecial (bc X) → (F.toSAWorld p L).IsZSpecial X) := by
  intro K hK hKi A C hA hC hdef S
  obtain ⟨w⟩ := hloc.local_witness K hK hKi A C
    ((SemiabelianVariety.isOrdinary_iff p L F A).mpr hA) hC hdef S
  let _ := w.instField; let _ := w.instFintype; have _ := w.instCharP; let _ := w.instTop
  have _ := w.instDiscrete; let _ := w.instR; have _ := w.instRFinite; let _ := w.instRk
  obtain ⟨P, hPm, hroots, hP⟩ := w.frobenius_poly
  have hP_frob : Polynomial.aeval
      (show AddMonoid.End (FormalPointsInf w.Φ) from FormalPointsInf.frobInf.toAddMonoidHom) P = 0 := by
    ext x
    apply w.ιF_injective
    rw [AddMonoid.End.zero_apply, map_zero,
      SAWorld.aeval_intertwine w.ιF _
        (show AddMonoid.End (SemiabelianVariety.RationalPoints w.Gk) from
          SemiabelianVariety.mapPoints w.φ) w.ιF_frob, hP, AddMonoid.End.zero_apply]
  have htf : ∀ (x : FormalPointsInf w.Φ) (n : ℕ), n ≠ 0 → n • x = 0 → x = 0 := by
    intro x n hn hx
    apply w.ιF_injective
    have ht : IsOfFinAddOrder (w.ιF x) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, by
        rw [← map_nsmul, hx, map_zero]⟩
    have h := w.redk_injOn
      (show ((⟨w.ιF x, w.ιF_mem_GkR x⟩ : w.GkR) : SemiabelianVariety.RationalPoints w.Gk) ∈ w.GkBar from
        w.torsion_mem_GkBar _ ht)
      (show ((0 : w.GkR) : SemiabelianVariety.RationalPoints w.Gk) ∈ w.GkBar from w.GkBar.zero_mem)
      (by rw [w.redk_ιF, map_zero])
    rw [map_zero]
    exact congrArg Subtype.val h
  refine ⟨w.k, w.instField, w.instFintype, w.instCharP, w.instTop, w.instDiscrete,
    LocalKbar w.k, inferInstance, inferInstance, inferInstance,
    w.F_loc.toSAWorld p (LocalKbar w.k), w.F_loc.prod w.A' w.C', w.chart.toLocalModel,
    w.ψ, w.IntR, w.R, w.instR, w.instRFinite, w.red, w.bc, w.cited', ⟨P, hPm, hroots, hP_frob⟩, htf,
    w.ψ_injective, w.mem_IntR_of_mem_S, ?_, w.red_eq_zero_iff,
    fun X hX => ⟨w.isClosed_bc X hX, w.isIrreducible_bc X hX, w.mem_bc_iff X hX,
      w.bc_subset_closure X hX, fun _ hsp => ?_⟩⟩
  · intro x n hn hx
    apply w.mem_IntR_of_mem_IntQ _ (w.ψ_mem_PerfPts x)
    apply w.mem_IntQ_of_zsmul _ n hn
    rw [← map_zsmul]
    exact w.IntR_le_IntQ hx
  · obtain ⟨X₀, hL, hΩ⟩ := w.exists_sub₀ X hX
    rw [← hL]
    rw [← hΩ] at hsp
    exact (w.zSp₀_iff_L X₀).1 ((w.zSp₀_iff_Ω X₀).2 hsp)

/-- **PROPOSITION 6.1 (`prop:perf`, Honest Scheme-Level Formulation wired through `ConstantFormalChart`):**
Proved directly via `ConstantFormalChart.toLocalModel` and `theorem_B_honest`. -/
theorem prop_6_1_honest
    (F : SemiabelianFoundations p L)
    (hW : (F.toSAWorld p L).Cited)
    (Ar : (F.toSAWorld p L).Arith)
    (hloc : HonestCitedLocal p L F Ar)
    (G : SemiabelianVariety L)
    (hG : SemiabelianVariety.InClass p G)
    (K₀ : Subfield L) (hK₀ : SubfieldFG K₀) (hGK : Ar.DefOver K₀ G)
    (Γ : AddSubgroup (SemiabelianVariety.RationalPoints G)) (hΓ : FiniteRank Γ)
    (hΓK : Γ ≤ Ar.Rat (perfSub K₀) G)
    (X : Set (SemiabelianVariety.RationalPoints G)) (hX : X ∈ Ar.ClosedOver K₀ G)
    (hXi : IsIrreducible X) (hd : X ⊆ closure (X ∩ Γ)) :
    SemiabelianVariety.IsSpecial p X :=
  OrdinaryML.prop_6_1_of_embedding (F.toSAWorld p L) hW Ar hloc.local_embedding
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

The local step of Proposition 6.1 executes our concrete `FormalGroupLaw` / `PadicAction` /
`formal_equations_of_closed` / `theorem_B_honest` stack via `HonestCitedLocal`.
Global geometric, arithmetic, and published inputs (`F`, `hW`, `Ar`, `hloc`, `h7`, `hg`) are
passed explicitly as hypotheses; strictly Lean's 3 standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). -/
theorem theorem_A_honest
    (F : SemiabelianFoundations p L)
    (hW : (F.toSAWorld p L).Cited)
    (Ar : (F.toSAWorld p L).Arith)
    (hloc : HonestCitedLocal p L F Ar)
    (h7 : (F.toSAWorld p L).CitedSec7 Ar)
    (hg : (F.toSAWorld p L).GeomSec7)
    (G : SemiabelianVariety L)
    (hG : SemiabelianVariety.InClass p G)
    (Γ : AddSubgroup (SemiabelianVariety.RationalPoints G)) (hΓ : FiniteRank Γ)
    (X : Set (SemiabelianVariety.RationalPoints G)) (hX : IsClosed X)
    (hXi : IsIrreducible X) (hd : X ⊆ closure (X ∩ Γ)) :
    SemiabelianVariety.IsSpecial p X :=
  OrdinaryML.theorem_A_of_prop61 (F.toSAWorld p L) hW Ar
    (fun G' hG' K₀ hK₀ hGK Γ' hΓ' hΓK X' hX' hXi' hd' =>
      OrdinaryML.prop_6_1_of_embedding (F.toSAWorld p L) hW Ar hloc.local_embedding
        G' hG' K₀ hK₀ hGK Γ' hΓ' hΓK X' hX' hXi' hd')
    h7 hg G (hG.toSAWorld p L F) Γ hΓ X hX hXi hd

end TheoremAHonest

end OrdinaryML.Honest
