-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.SpreadInputs
public import OrdinaryML.Honest.Arithmetic
public import OrdinaryML.Honest.Schemes
public import OrdinaryML.Honest.FormalGroupLaw
public import OrdinaryML.Honest.PadicAction
public import OrdinaryML.Honest.LocalDefs
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Comparator statements for Theorems A and B and Proposition 6.1

Main local theorem (`thm:B`) of *Full Mordell–Lang Conjecture Proven in Positive Characteristic
for Ordinary Semiabelian Varieties*:

Let `k = 𝔽_q` of characteristic `p`, `R = k[[t]]`, `K = k((t))`, `K̄ = AlgebraicClosure K`,
`Φ` a `g`-dimensional commutative formal group law over `k`, `G_Kbar` a semiabelian variety over
`K̄` equipped with a `ConstantFormalChart C` over `R`, `M ⊆ 𝒫(R)` a finitely generated
`ℤ_p`-submodule of `𝒫(R_∞)` with `F(M) ⊆ M` for coordinatewise `q`-power Frobenius, and `V = ⋃_{n ≥ 0} F^{-n} M`.
Then for every Zariski-closed subvariety `X ⊆ G_Kbar(K̄)`, there exist finitely many `a_i ∈ V`
and subsets `T_i ⊆ V` with `F(T_i) = T_i` such that `X(K̄) ∩ V = ⋃_i (a_i + T_i)`.

The local result takes an injective formal chart with the stated affine
equations. The global results take group-scheme geometry, models over
fields of definition with affine covers, descent of individual objects,
individual good ordinary and constant models, the two projections over
their fields of definition, section germs, smooth coordinates and
base-change data. They also use the standard formal and integral point
descriptions, comparison in the one-slope case, torsion counts,
dimension bounds and the cited results of Pink–Rössler, Chai–Oort,
Ziegler and Ghioca–Moosa. See the guide for the precise hypotheses.
-/

@[expose] public section

namespace OrdinaryML.Honest

/-- §§3–4, Theorem B (`thm:B`): let `k = 𝔽_q` have characteristic `p` and the discrete topology, `Φ` a `g`-dimensional
commutative formal group law over `k`, `G_Kbar` a semiabelian variety over
`AlgebraicClosure (k((t)))` with a `ConstantFormalChart C`, `M ⊆ 𝒫(R)` a finitely generated
`ℤ_p`-submodule of `𝒫(R_∞)` with `F(M) ⊆ M` for coordinatewise `q`-power Frobenius, and `V = ⋃_{n ≥ 0} F^{-n} M`. For every Zariski-closed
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

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]

/-- Proposition 6.1. Over algebraically closed `L` of characteristic `p > 0`, take `G`
isogenous to an ordinary times a constant semiabelian variety. Suppose the chosen model of G
has base contained in a finitely generated K₀, the closed irreducible X
is defined over K₀ in that model, and a finite-rank subgroup rational
over its perfect closure meets X densely. Given F, hW, D and hloc,
X is a translate of the image under a closed immersion of a full
inverse image of a constant closed subset under a surjection onto a
constant semiabelian variety. -/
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
    SemiabelianVariety.IsSpecial p X := by
  sorry

/-- Theorem A. Over algebraically closed `L` of characteristic `p > 0`, for a semiabelian group isogenous to an ordinary factor times a constant
factor, an irreducible closed set meeting a finite-rank group densely is a
translate of the image under a closed immersion of a full inverse image
of a constant closed subset under a surjection onto a constant
semiabelian variety. The hypotheses F, hW, D, hloc, h7 and hg
supply the geometric, arithmetic and cited inputs listed in the guide. -/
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
    SemiabelianVariety.IsSpecial p X := by
  sorry

end OrdinaryML.Honest
