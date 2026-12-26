<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda accepted the proofs. Comparator matched all three Lean statements.**

One statement, Theorem B, is proved for a specified constant formal chart and module. Proposition 6.1 and Theorem A are conditional on the stated inputs. Some short steps of this paper’s own proof remain hypotheses. They include the expansion map, injective chart and affine equations, polarization restriction, quotient topology, divisibility and closed images, torsion and rank formulas, constant models, field descent, separate good models with projections and section germs, reduction at finite levels and evaluation on the constant and special fibres. In particular, `HonestCitedLocal.completion` supplies the smooth parameters, formal kernel ranks and Ziegler comparison for the ordinary model. `HonestCitedLocal.geometry` supplies the base change of closed sets compatible with the constructed product point map. The external results are not proved in Lean.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean 4.35.0 checked the proofs and replayed the compiled modules. | Passed |
| nanoda | The bundled checker and nanoda 0.4.32 accepted the exported solution. | Passed |
| Comparator | The standard run matched the proofs to their Lean statements, including the hypotheses. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mordell-lang-ordinary-semiabelian-varieties/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 3 of the paper.
Lean 4 source: https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/lean

# Full Mordell–Lang for ordinary semiabelian varieties in positive characteristic

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties).

The global proofs assume background geometry of semiabelian groups, dimensions, fields of definition with affine covers, individual descent and spreading, smooth local coordinates, base change, reduction and formal group coordinates. The explicit inputs include results of Pink–Rössler, Chai–Oort, Ziegler, Ghioca–Moosa and the Stacks Project. The external inputs are not formalized in Lean. They include the positive-characteristic Manin–Mumford theorem, the dense invariant-set criterion, the uniform torsion covering and bounded-degree finiteness for torsion. The proof of the integral comparison uses Ziegler's single-slope result. The alternative Cartier-duality argument in §6 is outside this formalization. The [guide](WHAT_TO_READ.md) explains the two model compatibilities and the auxiliary assertions left out.

## What the statements say

**Theorem B** (`theorem_B_honest`) takes a Zariski-closed X and a finitely generated p-adic submodule M of the integral formal points with F(M) contained in M. Here F raises the coordinates to the q-th power, where q is the size of the residue field. It proves the finite decomposition of the intersection of X with the union of all inverse Frobenius images of M. It works on a `SemiabelianVariety` over the algebraic closure of a Laurent series field, with a commutative formal group law over the finite residue field. The `ConstantFormalChart` supplied in this statement includes the homomorphism `emb`, its injectivity `emb_injective`, and the affine equations property `closed_cut_out`. Lean constructs the formal points, proves continuity in the scalar at each fixed integral point, obtains compactness of the coordinate image from this continuity and finite generation of the integral module, descends equations to one finite level and proves the decomposition. The multiplicative group examples in `SanityHonest.lean` use an infinite module for both the whole group and a proper closed singleton.

**Theorem A** (`theorem_A_honest`) takes a semiabelian variety over an algebraically closed field of positive characteristic, isogenous to an ordinary factor times a constant factor. Either factor may be trivial. A closed irreducible subvariety meeting a finite-rank subgroup densely is a translate of the full inverse image of a constant closed subvariety under a surjection from a semiabelian subvariety. **Proposition 6.1** (`prop_6_1_honest`) proves this conclusion for a finitely generated field containing the base of the chosen group model, with X defined over that field and the subgroup rational over its perfect closure on that model.

The two global statements share the geometric, descent and local inputs below. They are theorem parameters. Only Theorem A takes the additional dimension estimates and the two torsion results in §7. The library contains no custom axiom declarations.

* `SemiabelianFoundations` supplies group-scheme geometry. This includes quotients and images, identity components, the universal abelian quotient, character duality, polarizations, dimension formulas and first-level torsion counts, constant models, multiplication kernels and Weil's Frobenius polynomial. The guide lists the hypotheses used in descent.
* `Descent` supplies group models over finitely generated fields with an identification of their geometric points and finite affine covers, descent of one closed set or morphism and flat base change of closed images. Lean constructs the arithmetic interface. `GeomSec7` gives the dimension bounds for Theorem A.
* `HonestCitedLocal` assumes that each factor spreads separately with one morphism and the section germs of its specified values. The first open has good ordinary reduction. The second model is constant. Other inputs are étale coordinates on a smooth locus, local products and integral models, affine base change, the ordinary comparison of laws, the constant factor's chart, the block form of the product law, compatible affine evaluation, and an injective special-fibre chart intertwining Frobenius. Lean constructs the joint specialization, the injective map on points and its compatibility with sections. It proves the first kernel equality, the identification on formal points, the product equivalence and density transfer.
* The formalization uses the Stacks Project background on finite presentation, smooth coordinates and flat base change as described in the guide. The scheme data include the usual stabilizer quotients, a common geometric model over an algebraic closure of the field of definition and its two base-change identifications.
* `SAWorld.Cited` and `SAWorld.CitedSec7` include the results of Pink–Rössler (Theorem 3.6(b)), Ziegler (Theorem 3.10), and Ghioca–Moosa (Lemma 2.3 and Claim 2.5). The local inputs use Ziegler (Lemma 3.4, Propositions 4.10–11, Lemma 4.18), Ghioca–Moosa (Fact 3.1) and the first-level rank formulas of Chai–Oort. See the [source qualifications](AUDIT_NOTES.md).

The [proof guide](WHAT_TO_READ.md) describes the deductions and the geometric inputs. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) distinguishes the three scheme statements from the auxiliary abstract interfaces. [THIRD_PARTY.md](THIRD_PARTY.md) gives the attributions.

## How to verify

Install Lean with [elan](https://github.com/leanprover/elan) and use the toolchain pinned in this directory. For the source scan, build and axiom audit, run the following from this directory.

    bash scripts/check.sh

The script checks the hashes in `FROZEN_STATEMENTS_SHA256SUMS`, builds the library and examples and compares the mapped axiom reports with [AUDIT.md](AUDIT.md).

The expected final lines are

    Audited 97 distinct declarations across 61 mapped rows (2 unmapped).
    PASS Published AUDIT.md matches the permitted axiom reports.
    PASS Build, source scan and mapped declaration audit.

See the [Comparator instructions](../comparator/README.md) for the three challenge statements, including the full list of hypotheses in each global statement.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
