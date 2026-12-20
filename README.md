# Full Mordell–Lang Conjecture Proven in Positive Characteristic for Ordinary Semiabelian Varieties

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (First version: December 20, 2026 UTC; simultaneous manuscript and Lean 4 formalization)  
**Preprint:** [Zenodo (`v1`): 10.5281/zenodo.25449621](https://doi.org/10.5281/zenodo.25449621) · [Latest version (Zenodo): 10.5281/zenodo.25449620](https://doi.org/10.5281/zenodo.25449620)  
**GitHub release tag:** [`v1`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([guide](lean/WHAT_TO_READ.md)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps)

[Read the v1 paper](paper/mordell_lang_ordinary_semiabelian_varieties_v1.pdf) · [v1 LaTeX source](paper/mordell_lang_ordinary_semiabelian_varieties_v1.tex)

## Overview

We prove the full Mordell–Lang conjecture in positive characteristic for every semiabelian variety isogenous to a product of an ordinary semiabelian variety and a constant ($`\overline{\mathbb{F}}_p`$-defined) semiabelian variety, in every dimension and for arbitrary finite-rank subgroups, with no restriction on $`p`$-power division points. To the extent permitted by Mathlib, these results are verified in Lean.

## Lean 4 Formalization

To the extent permitted by Mathlib, these results are verified in Lean 4 (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`).

- **Lean source (`v1`):** [`lean/`](lean/) ([guide](lean/WHAT_TO_READ.md), [claim map](lean/CLAIM_MAP.tsv))
- **Comparator harness:** [`comparator/`](comparator/)
- **Scope:** Verifies Lemma 2.1 at each finite level and derives decomposition (4) under the formal coordinate, Frobenius, compactness, and neighborhood hypotheses of Sections 3–4 for a Noetherian family of closed traces stable under the orbit intersections in Section 4.2, together with the torsion count in Lemma 5.1, the companion-matrix and Bézout steps in Lemma 5.2, the rank arithmetic in Lemma 7.1, and the field-degree bounds in Section 7.1. Theorems A and B and Proposition 6.1 are not formalized as stated.

## Contents

- `paper/mordell_lang_ordinary_semiabelian_varieties_v1.pdf` — Version v1 preprint (11 pages, US Letter)
- `paper/mordell_lang_ordinary_semiabelian_varieties_v1.tex` — Standalone LaTeX source for version v1
- `lean/` — Lean 4 formalization, claim map, audit scripts, and [verification guide](lean/WHAT_TO_READ.md)
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/mordell_lang_ordinary_semiabelian_varieties_v1.pdf` and `paper/mordell_lang_ordinary_semiabelian_varieties_v1.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (30 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:01:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
