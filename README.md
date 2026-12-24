# Full Mordell–Lang Conjecture Proven in Positive Characteristic for Ordinary Semiabelian Varieties

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**MathPreprints:** [mathpreprints.org/RMQEK.BQDUU](https://mathpreprints.org/RMQEK.BQDUU)  
**Version:** `v3` (First version: December 20, 2026, 12:00 UTC; This version: 2026-12-24, 17:06 UTC; mathematics unchanged since `v1`)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25607701](https://doi.org/10.5281/zenodo.25607701) · [Zenodo (`v2`): 10.5281/zenodo.25452183](https://doi.org/10.5281/zenodo.25452183) · [Zenodo (`v1`): 10.5281/zenodo.25449621](https://doi.org/10.5281/zenodo.25449621) · [Latest version (Zenodo): 10.5281/zenodo.25449620](https://doi.org/10.5281/zenodo.25449620) · [Hexagon: 2612.05467](https://hexagonmath.org/2612.05467)  
**GitHub release tags:** [`v3`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v3) · [`v2`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v2) · [`v1`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v1) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps)

[Read the `v3` paper](paper/mordell_lang_ordinary_semiabelian_varieties_v3.pdf) · [`v3` LaTeX source](paper/mordell_lang_ordinary_semiabelian_varieties_v3.tex)

## Abstract

We prove the full Mordell–Lang conjecture in positive characteristic for ordinary semiabelian varieties, in every dimension and for arbitrary finite-rank subgroups. In particular, there is no restriction on the powers of the characteristic occurring in division points. The result also holds for any semiabelian variety isogenous to a product of an ordinary semiabelian variety and a semiabelian variety defined over a finite field. Let L be algebraically closed of characteristic p > 0, let G be such a semiabelian variety over L, and let Gamma be a subgroup of G(L) of finite rational rank. If Gamma meets an irreducible closed subvariety X densely, then a translate of X is the full inverse image of a subvariety defined over the algebraic closure of F_p under a surjective homomorphism from a semiabelian subvariety of G to a semiabelian variety defined over the algebraic closure of F_p. Our local result describes the intersection of an algebraic subvariety with a subgroup of the formal neighborhood of the identity at a place of good reduction. When the formal group has a model over the finite residue field, take a compact finitely generated Frobenius-stable Z_p-module and the union of all its inverse Frobenius images. The intersection with this union is a finite union of translates of sets invariant under Frobenius in both directions. Separating a leading term at unbounded Frobenius depth reduces the problem to proper closed subsets, avoiding any finite generation assumption on the group of perfect points.

## Lean 4 Formalization (Partial; Full Formalization Forthcoming)

The existing partial Lean 4.35.0 formalization preserved in [`lean/`](lean/) (unchanged from tag `v2`; checked with `lake comparator` using `nanoda 0.4.32`) contains 24 compared statements: 17 proved unconditionally and 7 proved from explicit hypotheses passed as theorem inputs (not custom Lean axioms). An audit of the `v2` formalization found that 26 of its 208 explicit hypotheses are steps of this paper itself alongside external citations and standard facts on semiabelian varieties and formal groups; full Lean formalization is forthcoming. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for the exact breakdown.

## Contents

- `paper/mordell_lang_ordinary_semiabelian_varieties_v3.pdf` — Preprint PDF (`v3`, 11 pages; MD5 `27cdf6ac6923be78e3346ccc5fc56ad8`)
- `paper/mordell_lang_ordinary_semiabelian_varieties_v3.tex` — Complete standalone LaTeX source (`v3`; MD5 `3ed0492587b8d00802aad8c34bd16223`)
- `lean/` — Partial Lean 4.35.0 formalization preserved from `v2` ([`lean/README.md`](lean/README.md))
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide (`nanoda 0.4.32`)
- `SHA256SUMS` — SHA-256 checksums for the `v3` release files (excluding `timestamps/`)

## License

- Manuscript (`paper/mordell_lang_ordinary_semiabelian_varieties_v3.pdf`, `paper/mordell_lang_ordinary_semiabelian_varieties_v3.tex`, and earlier tagged manuscript versions): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v1/SHA256SUMS.txt) (30 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:01:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v2/SHA256SUMS.txt) (51 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 13:05:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981065** (`2026-12-21 13:24:15 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 17:06:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
