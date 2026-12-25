# What to read

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

This folder proves in Lean 4.35.0 the claims of *Full Mordell–Lang Conjecture Proven in Positive Characteristic for Ordinary Semiabelian Varieties* (`v3` TeX source sha256 `01d50a98e9524c9114ca3f0e68583f170512a4c67a9fa2c16fd84f17d8d1205c`):

- **Unconditional scheme & formal-group Theorem B (`OrdinaryML.Honest.theorem_B_honest`)**, built directly on Mathlib's `Scheme`, `Grp (Over (Spec (.of L)))`, `SemiabelianVariety`, multidimensional commutative formal group laws `FormalGroupLaw k (Fin g)`, concrete formal points `FormalPointsInf Φ = 𝒫(R_∞)`, a proved continuous `ℤ_p`-module action (`continuous_coord_smul_inf`), and linear-system descent (`formal_equations_of_closed`) on a `ConstantFormalChart`. This is the sole theorem selected in `comparator/Challenge.lean` and `comparator/comparator.json`.
- **Scheme-level global Theorem A (`OrdinaryML.Honest.theorem_A_honest`) and Proposition 6.1 (`OrdinaryML.Honest.prop_6_1_honest`)**, wired through `HonestCitedLocal` and `ConstantFormalChart.toLocalModel` so the local step executes `theorem_B_honest`, with global algebraic-geometry foundations (`SemiabelianFoundations`, `SAWorld.Arith`, `SAWorld.GeomSec7`), published theorems (`[PR]`, `[Z]`, indexed `[GM, Lemma 2.3]` and `[GM, Claim 2.5]`), and the §6 local spreading-out / `ConstantFormalChart` witness (`HonestCitedLocal`) passed explicitly as typed hypotheses.
- **All supporting algebraic/combinatorial steps and abstract-interface theorems** from `v2`/`v3` (`OrdinaryML/Paper/Statements.lean`).

The Lean files contain no custom axioms and no `sorry`; `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` for every declaration.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). Scope classes:
- `UNCONDITIONAL-CORE`: proved outright under the stated mathematical hypotheses on concrete Mathlib / `OrdinaryML.Honest` objects.
- `PROVED GIVEN`: proved for every model of the explicit typed interfaces named in the row.
- `STANDARD INPUT` and `CITED INPUT`: interface rows recording standard facts or published results of other papers.

[AUDIT.md](AUDIT.md) lists the kernel axioms Lean reports for every mapped declaration. [AUDIT_NOTES.md](AUDIT_NOTES.md) records two source qualifications (Chai–Oort `n = 1` and the indexed form of `[GM, Lemma 2.3]` vs. lines 320 and 330 of the `v3` manuscript). [THIRD_PARTY.md](THIRD_PARTY.md) lists Apache-2.0 definitional attributions.

## Module layout (`OrdinaryML/Honest/`)

- [OrdinaryML/Honest/Schemes.lean](OrdinaryML/Honest/Schemes.lean): `GroupScheme`, `AbelianVariety`, `splitTorus`, `IsTorus`, `IsSemiabelian`, `SemiabelianVariety`, `RationalPoints` (honest `L`-points with Zariski subspace topology via `pointEquivClosedPoint`), `NoetherianSpace`, `T1Space`, `continuous_add_left`, `continuous_neg`, `continuous_mapPoints`, `isClosedEmbedding_of_isClosedImmersion`, `AbelianVariety.nonempty_scheme`, `AbelianVariety.pRank` (over `[IsAlgClosed F]`), and presentation-independent `IsOrdinary`, `IsConstant`, `ConstClosed`, `IsIsogeny`, `InClass`, and `IsSpecial`.
- [OrdinaryML/Honest/FormalGroupLaw.lean](OrdinaryML/Honest/FormalGroupLaw.lean): multidimensional commutative formal group laws `FormalGroupLaw O ι`, concrete formal-point group `FormalPointsR Φ = 𝒫(R)` (addition via `Φ.F` and inverse by well-founded degree recursion), Frobenius endomorphism `frobR`, concrete direct limit `FormalPointsInf Φ = 𝒫(R_∞)`, Frobenius automorphism `frobInf`, and level coordinates `coord` / `levCoord`.
- [OrdinaryML/Honest/PadicAction.lean](OrdinaryML/Honest/PadicAction.lean): concrete `Module ℤ_[p] (FormalPointsR Φ)` and `Module ℤ_[p] (FormalPointsInf Φ)` constructed via the inverse limit of `n`-th partial truncations, proving `continuous_coord_smul_inf` (continuity of the `ℤ_p`-action in the `t`-adic topology).
- [OrdinaryML/Honest/LocalDefs.lean](OrdinaryML/Honest/LocalDefs.lean): `LocalKbar k = AlgebraicClosure (LaurentSeries k)`, `frobQ`, level embeddings `ιR n`, `ιK n`, perfect union `KInf p k`, `packRingHom`, `evalFormal`, `evalFormalInf`, and `ConstantFormalChart`. (Definition-only module imported by `comparator/Challenge.lean`; no proof imports.)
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

The folder [comparator](../comparator) holds `Challenge.lean` (stating `OrdinaryML.Honest.theorem_B_honest` with proof left open and importing only definition modules) and `comparator.json`. See [comparator/README.md](../comparator/README.md) for the `lake comparator` and NanoDa 0.4.32 commands.

## References

- [Chai–Oort] C.-L. Chai and F. Oort, *Moduli of abelian varieties and p-divisible groups*, Arithmetic Geometry, Clay Math. Proc. 8 (2009), 441–536.
- [GM] D. Ghioca and R. Moosa, *Division points on subvarieties of isotrivial semi-abelian varieties*, Int. Math. Res. Not. 2006, Art. ID 65437.
- [Milne] J. S. Milne, *Abelian varieties*, in Arithmetic Geometry (1986), Prop. 12.1.
- [PR] R. Pink and D. Rössler, *On ψ-invariant subvarieties of semiabelian varieties and the Manin–Mumford conjecture*, J. Algebraic Geom. 13 (2004), 771–798.
- [Scanlon] T. Scanlon, *A positive characteristic Manin–Mumford theorem*, Compos. Math. 141 (2005), 1351–1364, Lemma 3.1 (as cited in [Z Prop. 4.19]).
- [Z] P. Ziegler, *Mordell–Lang in positive characteristic*, Rend. Semin. Mat. Univ. Padova 134 (2015).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
