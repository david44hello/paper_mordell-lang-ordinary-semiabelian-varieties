# The Full Mordell–Lang Conjecture Holds in Every Dimension for Ordinary Semiabelian Varieties in Positive Characteristic

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/RMQEK.BQDUU  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25680512  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25449620  
**Hexagon Math:** https://hexagonmath.org/2612.05467

## Abstract

We prove the full Mordell–Lang conjecture in positive characteristic for ordinary semiabelian varieties in every dimension and for arbitrary finite-rank subgroups, without assuming finite generation of perfect points. Let L be an algebraically closed field of characteristic p > 0, let G/L be isogenous to a product of an ordinary and a constant semiabelian variety over the algebraic closure of F_p, and let Γ ≤ G(L) have finite rank. If an irreducible closed subvariety X ⊆ G meets Γ densely, then a translate of X is the full reduced inverse image of a constant subvariety under a surjection from a semiabelian subvariety of G onto a constant semiabelian variety. The proof uses a local decomposition over the uncompleted perfection of F_q[[t]]: for a semiabelian scheme over F_q[[t]] with a constant formal group model, the intersection of any closed subvariety of its geometric generic fiber with the inverse q-Frobenius hull of a compact finitely generated q-Frobenius-stable Z_p-module of integral formal points reducing to the identity is a finite union of translates of bilaterally q-Frobenius-invariant sets.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). Theorem B is proved for the specified constant formal chart and module, and Proposition 6.1 and Theorem A are derived from named geometric, descent, local, and cited external inputs (including Pink–Rössler, Chai–Oort, Ziegler, Ghioca–Moosa, and the Stacks Project) passed as explicit theorem parameters (these external inputs are not formalized in Lean, and not custom axioms). Some short steps of this paper's own proof remain explicit hypotheses (including `HonestCitedLocal.completion` and `HonestCitedLocal.geometry`), and the alternative §6 Cartier-duality argument is outside Lean; see [`lean/README.md`](lean/README.md) and [`comparator/README.md`](comparator/README.md).

Theorem numbers as in version 5 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mordell-lang-ordinary-semiabelian-varieties/

## Contents

- `paper/mordell_lang_ordinary_semiabelian_varieties_v5.pdf`: the paper (v5, 15 pages).
- `paper/mordell_lang_ordinary_semiabelian_varieties_v5.tex`: its LaTeX source.
- `paper/figures/`: vector figures included by the LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v1/SHA256SUMS.txt) (30 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:01:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v2/SHA256SUMS.txt) (51 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 13:05:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981065** (`2026-12-21 13:24:15 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 17:06:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 07:50:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981664** (`2026-12-26 08:17:33 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 09:10:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981820** (`2026-12-27 09:37:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
