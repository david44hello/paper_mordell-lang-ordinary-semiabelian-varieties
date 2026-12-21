# Full Mordell–Lang Conjecture Proven in Positive Characteristic for Ordinary Semiabelian Varieties

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 21, 2026, 12:26 UTC; Lean 4 files updated, mathematics unchanged since `v1`; first version December 20, 2026, 12:00 UTC)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25452183](https://doi.org/10.5281/zenodo.25452183) · [Zenodo (`v1`): 10.5281/zenodo.25449621](https://doi.org/10.5281/zenodo.25449621) · [Latest version (Zenodo): 10.5281/zenodo.25449620](https://doi.org/10.5281/zenodo.25449620)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v2) · [`v1`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v1) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps)

[Read the `v2` paper](paper/mordell_lang_ordinary_semiabelian_varieties_v2.pdf) · [`v2` LaTeX source](paper/mordell_lang_ordinary_semiabelian_varieties_v2.tex)

## Abstract

We prove the full Mordell–Lang conjecture in positive characteristic for ordinary semiabelian varieties, in every dimension and for arbitrary finite-rank subgroups. In particular, there is no restriction on the powers of the characteristic occurring in division points. The result also holds for any semiabelian variety isogenous to a product of an ordinary semiabelian variety and a semiabelian variety defined over a finite field. Let L be algebraically closed of characteristic p > 0, let G be such a semiabelian variety over L, and let Gamma be a subgroup of G(L) of finite rational rank. If Gamma meets an irreducible closed subvariety X densely, then a translate of X is the full inverse image of a subvariety defined over the algebraic closure of F_p under a surjective homomorphism from a semiabelian subvariety of G to a semiabelian variety defined over the algebraic closure of F_p. Our local result describes the intersection of an algebraic subvariety with a subgroup of the formal neighborhood of the identity at a place of good reduction. When the formal group has a model over the finite residue field, take a compact finitely generated Frobenius-stable Z_p-module and the union of all its inverse Frobenius images. The intersection with this union is a finite union of translates of sets invariant under Frobenius in both directions. Separating a leading term at unbounded Frobenius depth reduces the problem to proper closed subsets, avoiding any finite generation assumption on the group of perfect points.

## Lean 4 Verification Scope

Lean 4 source: [`lean/`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v2/lean) (Lean `v4.35.0`, Mathlib `v4.35.0`, checked with `lake comparator` using `nanoda 0.4.32`, `24` compared statements):
- **17 of 24** checked statements are proved unconditionally (Lemma 2.1, the finite-rank criterion of Section 1, Frobenius persistence, the division hull and Frobenius polynomial of Section 3.1, the five reduction steps of Sections 3–4, the torsion count for Lemma 5.1, the companion matrix and Bézout steps for Lemma 5.2, the rank arithmetic for Lemma 7.1, and the three degree bounds of Section 7.1).
- **7 of 24** checked statements (Theorems A and B, Proposition 6.1, Lemmas 5.1, 5.2 and 7.1, and the base-change clause of Lemma 5.1) are proved from explicit hypotheses passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). These hypotheses are standard facts on semiabelian varieties, formal groups and fields of definition, and cited results of Pink–Rössler [PR], Ziegler [Z] and Ghioca–Moosa [GM], each in its source's own terms.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem cross-references.

## Contents

- `paper/mordell_lang_ordinary_semiabelian_varieties_v2.pdf` — Preprint PDF (`v2`, 11 pages; MD5 `23420ec37d5e416af331ef0339c416eb`)
- `paper/mordell_lang_ordinary_semiabelian_varieties_v2.tex` — Complete standalone LaTeX source (`v2`; MD5 `48f2373faa278db7c3f5a0f863cdf607`)
- `lean/` — Lean 4 (`v4.35.0`) formalization (`24` compared statements: `17` unconditional + `7` from explicit hypotheses passed as theorem inputs)
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide (`nanoda 0.4.32`)
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files (excluding `timestamps/`; `timestamps/v1/` carries the separate signed `v1` timestamp manifest anchored in Bitcoin block `#980924`)

## License

- Manuscript (`paper/mordell_lang_ordinary_semiabelian_varieties_v2.pdf`, `paper/mordell_lang_ordinary_semiabelian_varieties_v2.tex`, and earlier `v1` manuscript files): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v1/SHA256SUMS.txt) (30 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:01:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/main/timestamps/v2/SHA256SUMS.txt) (51 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 13:05:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981065** (`2026-12-21 13:24:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
