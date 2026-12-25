-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.Schemes
public import OrdinaryML.Honest.FormalGroupLaw
public import OrdinaryML.Honest.PadicAction
public import OrdinaryML.Honest.LocalDefs
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Comparator Challenge Statement (Theorem B)

Main local theorem (`thm:B`) of *Full Mordell–Lang Conjecture Proven in Positive Characteristic
for Ordinary Semiabelian Varieties*:

Let `k = 𝔽_q` of characteristic `p`, `R = k[[t]]`, `K = k((t))`, `K̄ = AlgebraicClosure K`,
`Φ` a `g`-dimensional commutative formal group law over `k`, `G_Kbar` a semiabelian variety over
`K̄` equipped with a `ConstantFormalChart C` over `R`, `M ⊆ 𝒫(R)` a finitely generated
`F`-stable `ℤ_p`-submodule of `𝒫(R_∞)`, and `V = ⋃_{n ≥ 0} F^{-n} M`.
Then for every Zariski-closed subvariety `X ⊆ G_Kbar(K̄)`, there exist finitely many `a_i ∈ V`
and subsets `T_i ⊆ V` with `F(T_i) = T_i` such that `X(K̄) ∩ V = ⋃_i (a_i + T_i)`.

Proved unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms. All supporting lemmas (`lemma_2_1`,
`formal_equations_of_closed`, and §§1–7 algebraic steps) and the conditional global reductions
(`theorem_A_honest`, `prop_6_1_honest`, `lemma_5_1`, `lemma_5_2`, `lemma_7_1`) remain proved in
the `OrdinaryML` library and audited in `lean/CLAIM_MAP.tsv` and `lean/AUDIT.md`.
-/

@[expose] public section

namespace OrdinaryML.Honest

/-- §§3–4, Theorem B (`thm:B`): let `k = 𝔽_q` of characteristic `p`, `Φ` a `g`-dimensional
commutative formal group law over `k`, `G_Kbar` a semiabelian variety over
`AlgebraicClosure (k((t)))` with a `ConstantFormalChart C`, `M ⊆ 𝒫(R)` a finitely generated
`F`-stable `ℤ_p`-submodule of `𝒫(R_∞)`, and `V = ⋃_{n ≥ 0} F^{-n} M`. For every Zariski-closed
subvariety `X ⊆ G_Kbar(K̄)`, `X(K̄) ∩ V` is a finite union of translates `a + T_a` with
`a ∈ V`, `T_a ⊆ V`, and `F(T_a) = T_a`. -/
theorem theorem_B_honest {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k]
    [CharP k p] [TopologicalSpace k] [DiscreteTopology k] {g : ℕ}
    {Φ : FormalGroupLaw k (Fin g)} {G_Kbar : SemiabelianVariety (LocalKbar k)}
    (C : ConstantFormalChart p k Φ G_Kbar)
    (M : Submodule ℤ_[p] (FormalPointsInf Φ))
    (hMR : M ≤ FormalPointsInf.PR Φ) (hMfg : M.FG)
    (hFM : ∀ x ∈ M, FormalPointsInf.frobInf x ∈ M)
    (X : Set (SemiabelianVariety.RationalPoints G_Kbar)) (hX : IsClosed X) :
    ∃ A : Set (FormalPointsInf Φ), A.Finite ∧ A ⊆ {x | ∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ M} ∧
      ∃ T : FormalPointsInf Φ → Set (FormalPointsInf Φ),
        (∀ a ∈ A, T a ⊆ {x | ∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ M} ∧
          FormalPointsInf.frobInf '' T a = T a) ∧
        {x | (∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ M) ∧ C.emb x ∈ X} =
          ⋃ a ∈ A, (a + ·) '' T a := by
  sorry

end OrdinaryML.Honest
