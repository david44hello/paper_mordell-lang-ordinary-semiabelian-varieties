# What to read

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

This folder accompanies *Full Mordell–Lang Conjecture Proven in Positive Characteristic for Ordinary Semiabelian Varieties* (`v3`, concept DOI `10.5281/zenodo.25449620`, version 3 DOI `10.5281/zenodo.25607701`, TeX source sha256 `01d50a98e9524c9114ca3f0e68583f170512a4c67a9fa2c16fd84f17d8d1205c`). The paper has **two main theorems** (Theorem A and Theorem B). This registry entry covers **one of the two main theorems** (Theorem B); the paper as a whole remains partial because Theorem A still assumes steps of this paper's own proof.

- **Compared in this entry — Unconditional scheme & formal-group Theorem B (`OrdinaryML.Honest.theorem_B_honest`)**, built directly on Mathlib's `Scheme`, `Grp (Over (Spec (.of L)))`, `SemiabelianVariety`, multidimensional commutative formal group laws `FormalGroupLaw k (Fin g)`, concrete formal points `FormalPointsInf Φ = 𝒫(R_∞)`, a proved continuous `ℤ_p`-module action (`continuous_coord_smul_inf`), and linear-system descent (`formal_equations_of_closed`) on a `ConstantFormalChart` (with explicit formal-chart interface fields `ConstantFormalChart.emb`, `ConstantFormalChart.emb_injective`, and `ConstantFormalChart.closed_cut_out`). `RegistryChallenge.lean` and `comparator.json` compare `OrdinaryML.Honest.theorem_B_honest` together with the 14 supporting lemmas required by its definitions.
- **Outside this entry — Partial scheme-level global Theorem A (`OrdinaryML.Honest.theorem_A_honest`) and Proposition 6.1 (`OrdinaryML.Honest.prop_6_1_honest`)**, wired through `HonestCitedLocal` and `ConstantFormalChart.toLocalModel` so the local step executes `theorem_B_honest`, while global algebraic-geometry foundations (`SemiabelianFoundations`, `SAWorld.Arith`, `SAWorld.GeomSec7`), published theorems (`[PR]`, `[Z]`, indexed `[GM, Lemma 2.3]` and `[GM, Claim 2.5]`), and steps of this paper's own proof (`exists_frobenius_factor`, `exists_complement_ranks`, `exists_frobenius_torus_abelian`, `immersion_torus_abelian_split`, `HonestLocalWitness` in `HonestCitedLocal`) are passed explicitly as typed hypotheses.
- **All supporting algebraic/combinatorial steps and abstract-interface theorems** (`OrdinaryML/Paper/Statements.lean`).

The library Lean files contain no custom axioms and no `sorry` (only `RegistryChallenge.lean` contains open proofs for comparator verification); `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` for every declaration.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). Scope classes:
- `UNCONDITIONAL-CORE`: proved outright under the stated mathematical hypotheses on concrete Mathlib / `OrdinaryML.Honest` objects.
- `PROVED GIVEN`: proved for every model of the explicit typed interfaces named in the row.
- `STANDARD INPUT` and `CITED INPUT`: interface rows recording standard facts or published results of other papers.

[AUDIT.md](AUDIT.md) lists the kernel axioms Lean reports for every mapped declaration. [AUDIT_NOTES.md](AUDIT_NOTES.md) records two source qualifications (Chai–Oort `n = 1` and the indexed form of `[GM, Lemma 2.3]` vs. lines 320 and 330 of the `v3` manuscript). [THIRD_PARTY.md](THIRD_PARTY.md) lists Apache-2.0 definitional attributions.

## Module layout (`OrdinaryML/Honest/`)

- [OrdinaryML/Honest/RegistryDefs.lean](OrdinaryML/Honest/RegistryDefs.lean): single-module definition file consolidating all definitions, structures, and instances appearing in the statement of `OrdinaryML.Honest.theorem_B_honest` (`GroupScheme`, `AbelianVariety`, `SemiabelianVariety`, `RationalPoints`, `FormalGroupLaw`, `FormalPointsR`, `frobR`, `FormalPointsInf`, `ofR`, `frobInf`, `coord`, `levCoord`, `smulR`, `instModulePadicIntR`, `instModulePadicIntInf`, `FormalPointsInf.PR`, `LocalKbar`, `frobQ`, `ιK`, `ιR`, `mvToPs`, `packRingHom`, `evalAtLevel`, `evalFormalA`, `evalFormal`, `ConstantFormalChart`), together with the proofs of the 14 definition-support lemmas listed in `comparator.json`.
- [OrdinaryML/Honest/Schemes.lean](OrdinaryML/Honest/Schemes.lean): scheme-level lemmas and Theorem A definitions (`pointToScheme_injective`, `NoetherianSpace`, `T1Space`, `continuous_add_left`, `continuous_neg`, `continuous_mapPoints`, `isClosedEmbedding_of_isClosedImmersion`, `AbelianVariety.nonempty_scheme`, `AbelianVariety.pRank`, `IsOrdinary`, `IsConstant`, `ConstClosed`, `IsIsogeny`, `InClass`, `IsSpecial`).
- [OrdinaryML/Honest/FormalGroupLaw.lean](OrdinaryML/Honest/FormalGroupLaw.lean): coordinate and Frobenius compatibility lemmas (`ofR_injective`, `frobInf_ofR`, `coord_ofR`, `coord_zero`, `levCoord_zero`, `levCoord_succ`, `levCoord_frob`).
- [OrdinaryML/Honest/PadicAction.lean](OrdinaryML/Honest/PadicAction.lean): proves `ofR_smul` and `continuous_coord_smul_inf` (continuity of the `ℤ_p`-action on `𝒫(R_∞)` in the `t`-adic topology).
- [OrdinaryML/Honest/LocalDefs.lean](OrdinaryML/Honest/LocalDefs.lean): perfect union `KInf p k`, denominator clearing (`exists_clear_denom`), `splitSeries`, `expandT`, `evalFormalA_eq_evalAtLevel`, and `evalFormalInf`.
- [OrdinaryML/Honest/LocalScheme.lean](OrdinaryML/Honest/LocalScheme.lean): proves `formal_equations_of_closed` (§3 linear-system descent via a `K_∞`-basis of `K̄`, Noetherianity of `K_∞ ⊗_R A`, and clearing denominators), `ConstantFormalChart.toLocalModel`, and **`theorem_B_honest`** (with compactness of `coord '' M` proved automatically from `M.FG` and `continuous_coord_smul_inf`).
- [OrdinaryML/Honest/WorldDefs.lean](OrdinaryML/Honest/WorldDefs.lean): `SemiabelianFoundations p L`, `toSAWorld`, `SemiabelianVariety.isOrdinary_iff`, `SemiabelianVariety.InClass.toSAWorld`, `HonestLocalWitness`, and `HonestCitedLocal`.
- [OrdinaryML/Honest/SchemeWorld.lean](OrdinaryML/Honest/SchemeWorld.lean): proves `HonestCitedLocal.local_embedding`, **`prop_6_1_honest`**, and **`theorem_A_honest`**.
- [OrdinaryML/Honest/SanityHonest.lean](OrdinaryML/Honest/SanityHonest.lean): non-trivial concrete 1D `𝔾_m` instantiation (`mulFormalGroupLaw`, `gmChart`, infinite non-zero `ℤ_p`-module `gmModuleM p = ℤ_p · ⟨t⟩`) executing `theorem_B_honest` on both `X = univ` (`sanity_theorem_B_gm`) and the proper closed singleton `X = {1 + t}` (`sanity_theorem_B_gm_proper`).

## Abstract interfaces & supporting proofs

- [OrdinaryML/Defs.lean](OrdinaryML/Defs.lean) & [OrdinaryML/FormalProduct.lean](OrdinaryML/FormalProduct.lean): abstract `FormalData` / `LocalModel` interfaces and their product construction.
- [OrdinaryML/World.lean](OrdinaryML/World.lean): abstract `SAWorld`, `Arith`, `GeomSec7`, `Cited`, `CitedSec7`, `CitedLocal`, `BaseChange`.
- [OrdinaryML/Paper/Statements.lean](OrdinaryML/Paper/Statements.lean): all 24 statements from `v2`/`v3` (including `lemma_2_1`, the §§3–4 local reduction theorems, and the algebraic steps of §§1, 3.1, 4, 5, 7.1).
- [Sanity.lean](Sanity.lean): trivial model witnessing joint satisfiability of the abstract `SAWorld` / `LocalModel` interfaces.

## Where Lean takes another route

- **Lemma 2.1:** proved by induction on the `t`-adic order of evaluated coefficients using Noetherianity of `k[[Z]]`, holding over any Noetherian commutative ring `k`.
- **§3 Equations (`formal_equations_of_closed`):** uses linear-system descent via a `K_∞`-basis of `K̄` on the formal trace ideal in `K_∞ ⊗_R A` (bypassing scheme-level Galois descent of `X` itself), then clears denominators to obtain integral series at one common finite level `a`.
- **§4 (`theorem_B_reduction`):** proved by nested induction (Noetherian induction on `X`, then induction on Frobenius depth) rather than minimal-depth representatives modulo the stabilizer `S` (`sec4_minimal_depth` is proved separately).
- **Lemma 5.2:** proved via `[Z, Thm. 3.10]` (which the paper notes suffices); the companion-matrix and Bézout steps of the direct argument are proved separately.
- **Theorem A (§7):** uses the full scheme-theoretic stabilizer quotient and Krull-height induction, with the true published indexed form of `[GM, Lemma 2.3]` (`AUDIT_NOTES.md`).

## Comparing the statement

[RegistryChallenge.lean](RegistryChallenge.lean) is a self-contained Mathlib-only challenge module stating `OrdinaryML.Honest.theorem_B_honest` and its 14 definition-support lemmas, compared against [RegistrySolution.lean](RegistrySolution.lean) using [comparator.json](comparator.json).

## References

- [Chai–Oort] C.-L. Chai and F. Oort, *Moduli of abelian varieties and p-divisible groups*, Arithmetic Geometry, Clay Math. Proc. 8 (2009), 441–536.
- [GM] D. Ghioca and R. Moosa, *Division points on subvarieties of isotrivial semi-abelian varieties*, Int. Math. Res. Not. 2006, Art. ID 65437.
- [Milne] J. S. Milne, *Abelian varieties*, in Arithmetic Geometry (1986), Prop. 12.1.
- [PR] R. Pink and D. Rössler, *On ψ-invariant subvarieties of semiabelian varieties and the Manin–Mumford conjecture*, J. Algebraic Geom. 13 (2004), 771–798.
- [Scanlon] T. Scanlon, *A positive characteristic Manin–Mumford theorem*, Compos. Math. 141 (2005), 1351–1364, Lemma 3.1 (as cited in [Z Prop. 4.19]).
- [Z] P. Ziegler, *Mordell–Lang in positive characteristic*, Rend. Semin. Mat. Univ. Padova 134 (2015), doi:10.4171/RSMUP/134-3.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
