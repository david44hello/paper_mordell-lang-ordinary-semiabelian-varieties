# Lean proofs: the separation lemma and the reduction of the local theorem for full Mordell–Lang for ordinary semiabelian varieties in positive characteristic

This folder proves in Lean 4, with Lean's mathematical library, the separation lemma (Lemma 2.1) at each finite level, the decomposition (4) of its local Theorem B under explicit hypotheses (equations in formal coordinates, compactness and the noetherian property), and selected algebraic steps of the proofs of Lemmas 5.1, 5.2 and 7.1 and of §§3.1, 4 and 7.1: the division hull of a Frobenius-stable module, the polynomial properties of the Frobenius polynomial, the companion matrix and Bézout identity of Lemma 5.2, the torsion count, and the degree bounds over a perfect field. Every theorem is proved outright, with its hypotheses stated in full. Theorems A and B themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 16 distinct declarations across 16 mapped rows (13 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
