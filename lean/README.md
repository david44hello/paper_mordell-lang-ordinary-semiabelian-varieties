<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The paper has two main theorems (Theorem A and Theorem B). This registry entry covers **one of the two main theorems**: **Theorem B** (`OrdinaryML.Honest.theorem_B_honest`), proved unconditionally from Lean's three standard axioms. The other main theorem (**Theorem A**) and Proposition 6.1 remain partial in the library and still assume algebraic-geometry foundations, cited literature results, and steps of this paper's own proof that are not formalized in Lean (zero custom Lean axioms).

| Check | Status | Notes |
| --- | --- | --- |
| Lean 4 | Passed | Lean 4.35.0 kernel check on all mapped declarations |
| nanoda | Passed | Independent kernel check (`nanoda 0.4.32`) |
| Comparator | Passed | The compared statement (`OrdinaryML.Honest.theorem_B_honest`) and its 14 definition-support lemmas match `RegistryChallenge.lean` |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mordell-lang-ordinary-semiabelian-varieties/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 3 of the paper.
Lean 4 source: https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/lean

# Lean 4 Formalization: Theorem B of *Full Mordell–Lang Conjecture Proven in Positive Characteristic for Ordinary Semiabelian Varieties*

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties).

## Exact Scope

The source paper has **two main theorems** (Theorem A and Theorem B). This registry entry covers **1 of the 2 main theorems** (Theorem B); the paper as a whole remains **partial** because Theorem A still assumes steps of our own proof.

1. **Theorem B (`OrdinaryML.Honest.theorem_B_honest`) — compared in this entry (unconditional from Lean's three standard axioms):**
   - Stated and proved directly over Mathlib `SemiabelianVariety`, multidimensional commutative formal group laws `FormalGroupLaw k (Fin g)` over `k = 𝔽_q`, concrete direct-limit formal points `FormalPointsInf Φ = 𝒫(R_∞)`, a proved continuous `ℤ_p`-module action (`continuous_coord_smul_inf`), and linear-system descent (`formal_equations_of_closed`) on a `ConstantFormalChart` over `R = k[[t]]`.
   - Compactness of `coord '' M` is derived automatically from `M.FG` and `continuous_coord_smul_inf`.
   - Three formal-chart interface fields of `ConstantFormalChart` are explicit parameters of Theorem B:
     - `ConstantFormalChart.emb` (group homomorphism `𝒫(R_∞) →+ G_Kbar(K̄)`),
     - `ConstantFormalChart.emb_injective` (injectivity of `emb`),
     - `ConstantFormalChart.closed_cut_out` (every Zariski-closed `X ⊆ G_Kbar(K̄)` is cut out on the affine neighborhood by an ideal `I ⊆ K̄ ⊗_R A` evaluated via `evalFormal θ`).
   - Joint consistency of all hypotheses of Theorem B is witnessed on non-trivial 1-dimensional multiplicative group `𝔾_m` examples (`OrdinaryML.Honest.Sanity.sanity_theorem_B_gm` and `sanity_theorem_B_gm_proper`, for `X = univ` and the proper closed singleton `X = {1 + t}`) over the non-zero infinite `ℤ_p`-module `gmModuleM p = ℤ_p · ⟨t⟩`.
   - `RegistryChallenge.lean` and `comparator.json` compare `OrdinaryML.Honest.theorem_B_honest` together with 14 supporting lemmas required by its definitions (proved in `OrdinaryML/Honest/RegistryDefs.lean`), using Mathlib-only imports.

2. **Theorem A (`OrdinaryML.Honest.theorem_A_honest`) and Proposition 6.1 (`OrdinaryML.Honest.prop_6_1_honest`) — partial global reductions (NOT compared in this entry):**
   - Stated on Mathlib `SemiabelianVariety L`, presentation-independent `SemiabelianVariety.InClass p G`, and scheme-level `SemiabelianVariety.IsSpecial p X`, wired directly through `HonestCitedLocal` and `ConstantFormalChart.toLocalModel` so the local step executes `theorem_B_honest` and derives the Frobenius annihilating polynomial from `[GM, Fact 3.1]`.
   - The following inputs are passed explicitly as typed hypotheses (`SemiabelianFoundations`, `SAWorld.Arith`, `SAWorld.GeomSec7`, `SAWorld.Cited`, `SAWorld.CitedSec7`, `HonestCitedLocal`) and are **not formalized in Lean** (never custom Lean axioms):
     - **Standard algebraic-geometry foundations not formalized in Lean:** SGA 3 quotients, Poincaré complete reducibility, Barsotti–Chevalley quotient uniqueness, prime-to-`p` torsion density, fields of definition, Galois orbits, and Krull dimension.
     - **Published literature results not formalized in Lean:** Pink–Rössler (`[PR, Thm. 3.6(b)]`), Ziegler (`[Z, Thm. 3.10, Lemma 3.4, Props. 4.10–4.11, Lemma 4.18, Prop. 4.19]`), and Ghioca–Moosa (`[GM, Lemma 2.3]` in its published indexed form with uniform bound `b`, `[GM, Claim 2.5]`, `[GM, Fact 3.1]`).
     - **Remaining steps of this paper's own proof not formalized in Lean (for Theorem A / Proposition 6.1 only):** pointwise-bijective radicial Frobenius factorization to constant groups (`exists_frobenius_factor`, §5 Lemma 5.1); abelian-dimension/p-rank complement splitting, torus-abelian Frobenius endomorphism, and subgroup splitting (`exists_complement_ranks`, `exists_frobenius_torus_abelian`, `immersion_torus_abelian_split`, §7 Lemma 7.1); and the §6 spreading-out / `ConstantFormalChart` / integral-points reduction kernel / local base-change density witness (`HonestLocalWitness` in `HonestCitedLocal`, §6 Proposition 6.1).

3. **Supporting lemmas and preserved abstract-interface statements (proved in `OrdinaryML`, outside `RegistryChallenge.lean`):**
   - `OrdinaryML.lemma_2_1`, `OrdinaryML.Honest.formal_equations_of_closed`, `OrdinaryML.Honest.continuous_coord_smul_inf`, the algebraic steps of §§1, 3.1, 4, 5, 7.1, and the abstract-interface statements in `OrdinaryML/Paper/Statements.lean` remain proved in `OrdinaryML` using only Lean's three standard axioms.
   - See [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [WHAT_TO_READ.md](WHAT_TO_READ.md), and [THIRD_PARTY.md](THIRD_PARTY.md) for the claim map, architecture notes, and third-party Apache-2.0 attributions.

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It verifies the hashes of the frozen statement/interface files (`FROZEN_STATEMENTS_SHA256SUMS`), scans every Lean source for forbidden constructs, builds `OrdinaryML`, `RegistrySolution`, `Sanity`, and `OrdinaryML.Honest.SanityHonest`, and checks that Lean's axiom reports for all 31 mapped declarations match `AUDIT.md`.

3. To run `lake comparator` against the self-contained challenge file `RegistryChallenge.lean`:

       lake comparator --config=comparator.json

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
