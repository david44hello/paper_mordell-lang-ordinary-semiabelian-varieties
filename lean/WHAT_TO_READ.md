# What to read

This folder proves in Lean 4 the separation lemma (Lemma 2.1) at each finite level, the decomposition (4) of Theorem B under explicit hypotheses (equations in formal coordinates, compactness and the noetherian property), and selected algebraic steps of the proofs of Lemmas 5.1, 5.2 and 7.1 and of §§3.1, 4 and 7.1 that can be stated with Lean's mathematical library (Mathlib). Theorems A and B and Proposition 6.1 themselves are not formalized: they concern semiabelian varieties, their subvarieties and isogenies, and the formal groups of semiabelian schemes over k[[t]], and this folder does not construct these objects. Every Lean theorem here is proved outright, with its hypotheses stated in full. No result of another paper is assumed, and the Lean files contain no axioms of their own.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The statements are in [OrdinaryML/Paper/Statements.lean](OrdinaryML/Paper/Statements.lean) and the shared definitions in [OrdinaryML/Defs.lean](OrdinaryML/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Series

A series H(t, Z) = Σ_i t^i H_i(Z) in k[[t, Z]], with Z a finite tuple of variables, is given by its coefficient series H_i(Z). The value H_i(z) at a tuple z of series with zero constant term is Mathlib's substitution `MvPowerSeries.subst`. The value H(u, z) = Σ_i u^i H_i(z), for u with zero constant term, is `evalAt u H z` in [OrdinaryML/Defs.lean](OrdinaryML/Defs.lean); H(t, z) is `evalAt X H z`. A tuple with coordinates in t^Q k[[t^Q]] is written w(t^Q) with w of zero constant term, using Mathlib's `PowerSeries.expand`.

## Proved

- `lemma_2_1` (Lemma 2.1): for a finite list of series over any noetherian commutative ring k, in particular k = 𝔽_q, there is b ≥ 1 such that for every Q > b and every z = w(t^Q) with w of zero constant term, H(t, z) = 0 forces H_i(z) = 0 for all i; then H(u, z) = 0 for every u of zero constant term, including u = 0.
- `sec2_frobenius_persistence` (§2, after Lemma 2.1): over a finite field k with q elements, for z of zero constant term and m ≥ 0, H_i(z^{q^m}) = 0 if and only if H_i(z) = 0.
- `sec3_1_division_hull` (§3.1): for a ℤ_p-module P without torsion killed by a nonzero integer, a ℤ_p-linear automorphism F and a submodule M satisfying (5) and, for each n, p^e M ⊆ F^n M for some e (which follows from the finite p-power index of F^n M), an element x lies in V = ⋃_n F^{-n} M if and only if [m] x ∈ M for some integer m ≠ 0.
- `sec3_1_frobenius_polynomial` (§3.1): if P₁ ∈ ℤ[T] is monic with every complex root of absolute value √q, q ≥ 2 and l ≥ 1, then P₁ · (T^l − q^l) is monic, has nonzero constant term and has no root of unity among its complex roots.
- `sec4_minimal_depth` (§4): for an automorphism F of an abelian group and subgroups M and S with F(S) = S, if n > 0 is least with F^n(x − s) ∈ M for some s ∈ S, then F^n(x − s) ∉ F M + S.
- `sec4_1_bounded_chart` and `sec4_2_unbounded_chart` (§4.1 and §4.2, from Lemma 2.1): see the next section.
- `theorem_B_reduction` (§4, proof of Theorem B): see the next section.
- `theorem_B_from_charts` (§§3–4, Theorem B from formal coordinates): see the next section.
- `sec5_1_torsion_count` (proof of Lemma 5.1): for ℓ ≥ 2, t' ≤ t and g' ≤ g, if ℓ^{m(t+2g)} ≤ c · ℓ^{m(t'+2g')} for all m, then t' = t and g' = g.
- `lemma_5_2_companion` (proof of Lemma 5.2): for P(U) = U^l + Σ_{i<l} b_i U^i with integer b_i, the integer matrix of D(z_0, …, z_{l−1}) = (z_1, …, z_{l−1}, −Σ [b_i] z_i) has determinant (−1)^l b_0 and P(D) = 0.
- `lemma_5_2_bezout` (proof of Lemma 5.2): if no complex r-th root of unity (r > 0) is a root of P ∈ ℤ[U], then A · P + B · (U^r − 1) is a nonzero integer for some A, B ∈ ℤ[U].
- `lemma_7_1_rank_split` (proof of Lemma 7.1): if r₁ ≤ d₁, r₂ ≤ d₂ and r₁ + r₂ = d₁ + d₂, then r₁ = d₁ and r₂ = d₂.
- `sec7_1_perfect_degree` (§7.1): over a perfect field K, an element of an algebraic closure with at most b distinct conjugates has degree at most b.
- `sec7_1_tuple_degree` (§7.1): over a perfect field K, a finite tuple of elements of an algebraic closure with at most b distinct conjugate tuples generates a field of degree at most b. This is the bound [K_*(a) : K_*] ≤ b for a point a in an affine chart.
- `sec7_1_compositum_degree` (§7.1): if two intermediate fields have degree at most b over K, the field they generate has degree at most b² < b² + 1.

## The reduction of Theorem B

`theorem_B_reduction` proves the passage from the local separation steps of §4 to the decomposition (4). It is stated for an abelian group V with a ℤ-action F by automorphisms (F j is the j-th power of the Frobenius), a subset M with F M ⊆ M such that every element x of V has F^n x ∈ M for some n (V is the union (3)), a topology on V, and a family P of subsets of V standing for the traces X(K̄) ∩ V of closed subvarieties. This intermediate reduction takes the following hypotheses, which are steps that the paper establishes:

1. P has no infinite strictly descending chain, and contains with each X the set X_y ∩ V = {u ∈ X : u + F^j y ∈ X for all j}.
2. M is compact, each y + F^c M is a neighbourhood of y in M, and each X ∩ F^{−N} M is compact (§3.1, §4.1).
3. At bounded depth, each point a of X ∩ F^{−N} M has a neighbourhood there on which a + F^j(x − a) ∈ X for all j (§4.1, from Lemma 2.1).
4. At unbounded depth, the remainder statement (9) holds: for each y ∈ M there is c > 0 such that, for n ≥ c and x ∈ X with F^n x − y ∈ F^c M, the point u = x − F^{−n} y satisfies u ∈ X and u + F^j y ∈ X for all j (§4.2, from Lemma 2.1).

The conclusion is (4): X is a finite union of translates a + T_a with F(T_a) = T_a.

Hypotheses 3 and 4 are derived from Lemma 2.1 in formal coordinates by `sec4_1_bounded_chart` and `sec4_2_unbounded_chart`. Their inputs are: a map Z giving the formal coordinates (series of zero constant term) of the points of M, on which F acts by raising to the q-th power; and finitely many series H(t, Z) over 𝔽_q that test membership in X at each finite level. For §4.1 the test is that a + F^{−N−m} v ∈ X exactly when H(t^{q^m}, Z(v)) = 0, in the chart about the centre a. For §4.2 the coordinates are those of (7), including t^{q^n}: F^{−n} v ∈ X exactly when H vanishes at t = 0, and F^{−n} v + F^{m−n} y ∈ X exactly when H vanishes at t^{q^m}. From these, the two rows prove the local cover of §4.1 and the remainder statement (9), with one depth threshold for all remainders and both directions of the orbit.

`theorem_B_from_charts` joins the three rows: if the traces are closed, each F^j is continuous, and the two systems of equations exist for every trace, every centre and every y ∈ M, then every trace is a finite union of translates a + T_a with F(T_a) = T_a. The compactness of X ∩ F^{−N} M is then derived from that of M.

Theorem B itself remains unformalized: the existence of such coordinates and equations for a semiabelian variety, the topology on the points with the continuity of F, the coset neighbourhoods and the closedness of the traces, the compactness of M, and the noetherian property of the traces and their stability under X ↦ X_y are not formalized. Mathlib has one-dimensional formal group laws over a commutative ring and their points, but not the formal groups of semiabelian schemes of higher dimension, their points over k[[t^{1/q^a}]] or the union of these levels.

## Not formalized

Theorems A and B as stated, and Proposition 6.1; the formal group of §3 and its points; the descent of equations to a finite level (§3); torsion-freeness, the ℤ_p-action and (5) in §3.1, which are hypotheses of `sec3_1_division_hull`; the fact that the Frobenius polynomial kills F; Lemmas 5.1 and 5.2 apart from their counting and matrix steps, including the results of Pink and Rössler; the constant formal group (10) of §6; Lemma 7.1 apart from its rank arithmetic; the reduction by the stabilizer in §7; and the two inputs of Ghioca and Moosa in §7.1. The equivalence in §1 between finite rank and containment in the division hull of a finitely generated group is not formalized. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names, for each, what is outside the formalization.

## Where Lean takes another route

- Lemma 2.1 is proved by induction on the order in t of the evaluated coefficients, using that finitely many coefficients generate the ideal of all of them; the printed proof uses that ideals of k[[t]] are closed and Nakayama's lemma. The Lean statement holds over any noetherian commutative ring k.
- `theorem_B_reduction` is proved by two nested inductions: noetherian induction on X and, when X_y = X, induction on the depth with the same centres. The printed proof instead chooses a representative of least depth modulo the stabilizer S, so that X_y is always proper. The step of the printed route that uses S is formalized separately as `sec4_minimal_depth`.
- Lemma 2.1 and Frobenius persistence are stated at one finite level k[[t]]. The paper's union R_∞ of levels is handled in the paper by passing to a common finite level, and a negative power of Frobenius is the case of a q^m-th root at a higher level; these passages are not formalized.
- The degree bounds of §7.1 are stated for field elements, finite tuples of coordinates and intermediate fields; the passage from a point of G to its coordinates in an affine chart is not formalized.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the 16 theorems of `OrdinaryML/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

The release was built from an empty project directory with `scripts/check.sh` on Lean 4.35.0 and the pinned Mathlib, which reproduced the three final lines above, and `#print axioms` gave exactly `propext`, `Classical.choice` and `Quot.sound` for each of the 16 theorems. The full export of the library was re-checked by seven kernel runs: Lean's own kernel (default and paranoid), lean4lean, con-leche, con-ron, and NanoDa (the bundled copy and the standalone NanoDa 0.4.32). `lake comparator` passed in standard and `--paranoid` modes from fresh sandboxes with the shipped `comparator.json`, using NanoDa 0.4.32.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
