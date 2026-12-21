# Lean proofs for full Mordell–Lang for ordinary semiabelian varieties in positive characteristic

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties).

This folder proves in Lean 4, with Lean's mathematical library, every claim of the paper. These are Theorems A and B, Proposition 6.1, Lemmas 2.1, 5.1, 5.2 and 7.1, and the steps of §§1, 3, 4, 6 and 7. Where the paper uses semiabelian varieties, isogenies or formal groups, which Lean's library does not have, the theorems are stated over interfaces. These are structures whose fields are standard facts or results cited from other papers, each in its source's own terms. The theorems are proved for every model of those interfaces, given the listed standard and cited inputs. No deduction of the paper is assumed, and some proofs follow different routes from the printed ones. There are no axioms beyond Lean's three standard ones.

What is proved, what each interface assumes, and where each input comes from: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 24 distinct declarations across 29 mapped rows (2 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
