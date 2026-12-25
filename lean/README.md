# Partial Lean 4 Formalization: Full Mordell–Lang for Ordinary Semiabelian Varieties in Positive Characteristic

**Status: Partial formalization (full formalization forthcoming).**

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties).

This folder provides a **partial** Lean 4 formalization of *Full Mordell–Lang Conjecture Proven in Positive Characteristic for Ordinary Semiabelian Varieties*. The comparison covers **24 declarations**:
- **17 unconditional supporting statements** proved in Lean 4 / Mathlib under their stated mathematical hypotheses;
- **7 conditional statements** (Theorems A and B, Proposition 6.1, and Lemmas 5.1, 5.2, and 7.1) stated over abstract interfaces (`OrdinaryML/Defs.lean`, `OrdinaryML/World.lean`, `OrdinaryML/Paper/Statements.lean`).

All 24 declarations use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom Lean axioms. However, the 7 conditional statements assume **steps proved in this paper itself** (26 of 208 explicit interface fields and hypotheses, audited independently) alongside separate standard algebraic-geometry / formal-group facts and cited published results (Pink–Roessler, Ziegler, Ghioca–Moosa).

## Steps of This Paper Assumed by the Partial Formalization

The following deductions of this paper are currently assumed as explicit interface fields or theorem hypotheses rather than proved in Lean (affecting Theorems A and B, Proposition 6.1, and Lemmas 5.1, 5.2, and 7.1):

1. **Continuous p-adic action on the union of formal levels (§3):** existence of the continuous `ℤ_p`-module action preserving integral points (`instModuleFP`, `PR`, `continuous_coord_smul` in `OrdinaryML/Defs.lean`).
2. **Coordinate Frobenius automorphism on the union of levels (§3):** q-power Frobenius automorphism preserving the integral level and capturing every formal point (`frob`, `frob_mem`, `exists_frob_pow_mem`, `coord_frob` in `OrdinaryML/Defs.lean`).
3. **Formal closure descent (§3):** every set of embedded formal points has closure defined over the perfect union (`closure_mem_closedInf` in `OrdinaryML/Defs.lean`).
4. **Formal power-series membership test across levels (§3, principal geometric input of Theorem B):** finite list of formal power series testing membership of every formal point at an admissible level (`expansion` in `OrdinaryML/Defs.lean`).
5. **Annihilating polynomial for formal Frobenius (§5):** good integer polynomial annihilating formal Frobenius (`hP` in Lemma 5.2, `OrdinaryML/Paper/Statements.lean`; discharged in the global proofs).
6. **Pointwise-bijective factorization to constant groups (§5):** factorization of a pointwise bijective homomorphism through a constant group preserving constant subvarieties (`exists_frobenius_factor` in `OrdinaryML/World.lean`).
7. **Semiabelian rank splitting, torus-abelian Frobenius endomorphism, and subgroup splitting (§7):** abelian dimension and p-rank splitting for surjections, torus-quotient Frobenius endomorphism inducing an isogeny on the abelian quotient, and splitting of semiabelian subgroups inside a torus-by-abelian product (`exists_complement_ranks`, `exists_frobenius_torus_abelian`, `immersion_torus_abelian_split` in `OrdinaryML/World.lean`).
8. **Compatible local model with good ordinary reduction (§6):** existence of a single compatible local model with good ordinary reduction and integral selected points (`local_witness`, `ordRed`, `mem_IntR_of_mem_S` in `OrdinaryML/World.lean`).
9. **Formal p-kernel rank and formal product identification (§6):** formal p-kernel rank `p^{t+g}` under ordinary reduction, constant formal-point model identification, and formal part of the local product model (`rank_kerP`, `formalA`, `Λ_formal` in `OrdinaryML/World.lean`).
10. **Special-fiber formal-point embedding and reduction injectivity (§§3, 5, 6):** embedding of formal points via the constant special fiber, Frobenius intertwining, integrality, vanishing modulo reduction, and injectivity of reduction on integral points algebraic over the residue field (`ιF_injective`, `ιF_frob`, `ιF_mem_GkR`, `redk_ιF`, `redk_injOn` in `OrdinaryML/World.lean`).
11. **Density under local base change (§6):** persistence of density of selected perfect-closure points under passage to the local algebraic closure (`bc_subset_closure` in `OrdinaryML/World.lean`).

Separately from the paper's own steps above, the interfaces also take standard algebraic-geometry / formal-group facts and cited external results of Pink–Roessler, Ziegler, and Ghioca–Moosa as explicit fields. For the statement map and interface layout, see [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [WHAT_TO_READ.md](WHAT_TO_READ.md) (note: `WHAT_TO_READ.md` preserves the earlier v2 file and has not yet been rewritten to separate own-paper steps from external inputs; this `README.md` supersedes its scope summary).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 24 distinct declarations across 29 mapped rows (2 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
