-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import OrdinaryML.World
public import OrdinaryML.Proofs.ChartLink
public import OrdinaryML.Proofs.TheoremB
public import OrdinaryML.Proofs.Stage2
public import OrdinaryML.Proofs.BaseChangeLemma
public import OrdinaryML.Proofs.Prop61
public import OrdinaryML.Proofs.TheoremA
public import OrdinaryML.Proofs.TupleDegree
public import OrdinaryML.Proofs.Companion
public import OrdinaryML.Proofs.Bezout
public import OrdinaryML.Proofs.Small
public import OrdinaryML.Proofs.Orbit
public import OrdinaryML.Proofs.Division
public import OrdinaryML.Proofs.Degree
public import OrdinaryML.Proofs.Series
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousOn

/-!
# Statements

Selected abstract results and supporting lemmas for the paper
*Full Mordell–Lang for ordinary semiabelian varieties in positive characteristic*.
Each docstring names the section of the paper. The abstract-interface statements below
(`Defs.lean`: `LocalModel`; `World.lean`: `SAWorld`, `Arith`, `GeomSec7`, `Cited`, `CitedSec7`,
`CitedLocal`, `BaseChange`) are proved for every model of their interfaces; the concrete
Mathlib scheme and multidimensional formal-group-law formulations live in `OrdinaryML.Honest`
(`OrdinaryML.Honest.formal_equations_of_closed`, `OrdinaryML.Honest.theorem_B_honest`,
`OrdinaryML.Honest.prop_6_1_honest`, `OrdinaryML.Honest.theorem_A_honest`). Some proofs follow
different routes from the printed ones (`WHAT_TO_READ.md`). The claim map and README distinguish the statements proved from the inputs supplied.
The library does not claim a separate proof for each intermediate assertion in the paper.
-/

@[expose] public section

open Polynomial IntermediateField Topology

namespace OrdinaryML

/-! ## §1 The finite-rank problem -/

/-- §1, Theorem A. Let `L` be algebraically closed of characteristic `p > 0` and `G/L`
isogenous to a product of an ordinary semiabelian variety and a constant one (either factor may
be trivial). Let `Γ ≤ G(L)` have finite rank and `X ⊆ G` be closed and irreducible with `X(L) ∩ Γ` Zariski
dense in `X`. Then `X` is special: `X = a + π⁻¹(X₀)` as in `(1)`. Semiabelian varieties over `L`
are seen through `SAWorld p L`; the inputs are the standard facts in `SAWorld`, `Arith`,
`GeomSec7` and the cited results in `Cited`, `CitedSec7`, `CitedLocal`. -/
theorem theorem_A {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
    (W : SAWorld p L) (hW : W.Cited) (Ar : W.Arith) (hloc : W.CitedLocal Ar)
    (h7 : W.CitedSec7 Ar) (hg : W.GeomSec7) (G : W.Obj) (hG : W.InClass G)
    (Γ : AddSubgroup (W.Pt G)) (hΓ : FiniteRank Γ) (X : Set (W.Pt G)) (hX : IsClosed X)
    (hXi : IsIrreducible X) (hd : X ⊆ closure (X ∩ Γ)) : W.IsSpecial X :=
  theorem_A_proof W hW Ar hloc h7 hg G hG Γ hΓ X hX hXi hd

/-- §1. Finite rank (`dim_ℚ (Γ ⊗ ℚ) < ∞`) is equivalent to containment in the division hull of a
finitely generated group: every element has a nonzero multiple in a fixed finitely generated
subgroup. -/
theorem sec1_finiteRank_iff {A : Type*} [AddCommGroup A] (Γ : AddSubgroup A) :
    FiniteRank Γ ↔ ∃ Γ₀ : AddSubgroup A, Γ₀.FG ∧ ∀ x ∈ Γ, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Γ₀ :=
  sec1_finiteRank_iff_proof Γ

/-! ## §2 Separating the coefficient variable -/

/-- §2, Lemma 2.1. For a finite list of series in finitely many variables `H(t, Z) = ∑_i t^i H_i(Z)` in `k[[t, Z]]` (here
over any noetherian commutative ring `k`, in particular `k = 𝔽_q`) there is `b ≥ 1` such that,
whenever `Q > b` and every coordinate of `z` lies in `t^Q k[[t^Q]]` (that is, `z = w(t^Q)` with `w`
of zero constant term), `H(t, z) = 0` forces `H_i(z) = 0` for every `i`. In particular the first
argument can then be replaced by any series of positive valuation, or by zero, keeping `z`
fixed. This helper is stated at one finite level `k[[t]]`. The passage from the union `R_∞` of
levels to a common finite level is made separately, in the proof of Theorem B, through the level
coordinates of `LocalModel` (`LocalModel.equations_of_levelClosed`). -/
theorem lemma_2_1 {k σ ι : Type*} [CommRing k] [IsNoetherianRing k] [Finite σ] [Finite ι]
    (H : ι → ℕ → MvPowerSeries σ k) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (Q : ℕ) (hQ : Q ≠ 0), b < Q → ∀ w : σ → PowerSeries k,
      (∀ s, PowerSeries.constantCoeff (w s) = 0) → ∀ r : ι,
        evalAt PowerSeries.X (H r) (fun s => PowerSeries.expand Q hQ (w s)) = 0 →
          (∀ i, MvPowerSeries.subst (fun s => PowerSeries.expand Q hQ (w s)) (H r i) = 0) ∧
          ∀ u : PowerSeries k, PowerSeries.constantCoeff u = 0 →
            evalAt u (H r) (fun s => PowerSeries.expand Q hQ (w s)) = 0 :=
  lemma_2_1_proof H

/-- §2, after Lemma 2.1 (first use). Over `k = 𝔽_q`, for a finite tuple `z` of series with zero constant terms, the vanishing of `H_i(z)` persists under
every integral power of the `q`-Frobenius on `z`, positive or negative: `H_i(z^{q^m}) = 0` if and
only if `H_i(z) = 0`, since `H_i` has coefficients in `k`. This is stated at one finite level
`k[[t]]` for `m ≥ 0`; a negative power is the case of a `q^m`-th root at a higher level, by
applying the equivalence to that root. This helper is stated at one finite level; the levels of
the local setup are handled in the proof of Theorem B (`LocalModel.levCoord`). -/
theorem sec2_frobenius_persistence {k σ : Type*} [Field k] [Fintype k] [Finite σ]
    (f : MvPowerSeries σ k) (z : σ → PowerSeries k)
    (hz : ∀ s, PowerSeries.constantCoeff (z s) = 0) (m : ℕ) :
    MvPowerSeries.subst (fun s => z s ^ (Fintype.card k ^ m)) f = 0 ↔
      MvPowerSeries.subst z f = 0 :=
  sec2_frobenius_persistence_proof f z hz m

/-! ## §3 The local theorem -/

/-- §3.1, after (5). Let `P` be a `ℤ_p`-module with no torsion killed by a nonzero integer, `F` a
`ℤ_p`-linear automorphism and `M` a submodule such that (5) `F^n M ⊆ p^a M` for `n ≫_a 0` and each
`F^n M` has finite `p`-power index in `M`. Then `V = ⋃_n F^{-n} M` is exactly the division hull of
`M`: `x ∈ V` if and only if `[m] x ∈ M` for some integer `m ≠ 0`. -/
theorem sec3_1_division_hull {p : ℕ} [Fact p.Prime] {P : Type*} [AddCommGroup P]
    [Module ℤ_[p] P] (htf : ∀ (m : ℤ) (x : P), m ≠ 0 → m • x = 0 → x = 0)
    (F : P ≃ₗ[ℤ_[p]] P) (M : Submodule ℤ_[p] P)
    (h5 : ∀ a : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x ∈ M, ∃ y ∈ M,
      (F ^ n) x = (p : ℤ_[p]) ^ a • y)
    (hidx : ∀ n : ℕ, ∃ e : ℕ, ∀ x ∈ M, ∃ y ∈ M, (p : ℤ_[p]) ^ e • x = (F ^ n) y) (x : P) :
    (∃ n : ℕ, (F ^ n) x ∈ M) ↔ ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ M :=
  sec3_1_division_hull_proof htf F M h5 hidx x

/-- §3.1, last paragraph. If `P₁ ∈ ℤ[T]` is monic with every complex root of absolute value
`√q` (the Frobenius polynomial of the abelian quotient) and `q ≥ 2`, `l ≥ 1`, then
`P = P₁ · (T^l - q^l)` is monic, has nonzero constant term and has no root of unity among its
complex roots. -/
theorem sec3_1_frobenius_polynomial (q l : ℕ) (hq : 2 ≤ q) (hl : 1 ≤ l) (P₁ : ℤ[X])
    (hP₁ : P₁.Monic) (hroots : ∀ z : ℂ, aeval z P₁ = 0 → ‖z‖ ^ 2 = q) :
    (P₁ * (X ^ l - C ((q : ℤ) ^ l))).Monic ∧ (P₁ * (X ^ l - C ((q : ℤ) ^ l))).coeff 0 ≠ 0 ∧
      ∀ ζ : ℂ, (∃ r : ℕ, 0 < r ∧ ζ ^ r = 1) → aeval ζ (P₁ * (X ^ l - C ((q : ℤ) ^ l))) ≠ 0 :=
  sec3_1_frobenius_polynomial_proof q l hq hl P₁ hP₁ hroots

/-! ## §4 Proof of the local decomposition -/

/-- §4, before §4.1. Let `F` be an automorphism of an abelian group, `M` a subgroup and `S` a
subgroup with `F(S) = S`. If `n > 0` is the least exponent with `F^n (x - s) ∈ M` for some
`s ∈ S`, then `w = F^n (x - s)` does not lie in `F M + S`: it lies in `C = M \ (F M + S)`. -/
theorem sec4_minimal_depth {P : Type*} [AddCommGroup P] (F : P ≃+ P) (M S : AddSubgroup P)
    (hS : ∀ s, s ∈ S ↔ F s ∈ S) (x s : P) (hs : s ∈ S) (n : ℕ) (hn : 0 < n)
    (hxs : (⇑F)^[n] (x - s) ∈ M) (hmin : ∀ n' < n, ∀ s' ∈ S, (⇑F)^[n'] (x - s') ∉ M) :
    ∀ v ∈ M, ∀ s' ∈ S, (⇑F)^[n] (x - s) ≠ F v + s' :=
  sec4_minimal_depth_proof F M S hS x s hs n hn hxs hmin

/-- §4.1, bounded depth, from Lemma 2.1. Assume `F M ⊆ M` and finitely many equations in finitely many coordinates. Let `X ⊆ V` be the trace of a closed subvariety, `a`
a centre with `F^N a ∈ M`, and `Z v` the formal coordinates (zero constant term) of `v ∈ M`, on
which `F` acts by the `q`-th power. Suppose membership of `a + F^{-N-m} v` in `X` is tested by the
equations `H(t, Z)` of `X` in the chart about `a` at level `N`, with `t` replaced by `t^{q^m}`.
If `F^N` is continuous and the sets `F^N a + F^c M` are neighbourhoods in `M`, then
`a + F^j (x - a) ∈ X` for all `j ∈ ℤ` on a neighbourhood of `a` in `X ∩ F^{-N} M`: the local
cover of §4.1. -/
theorem sec4_1_bounded_chart {k σ ι V : Type*} [Field k] [Fintype k]
    [Finite σ] [Finite ι] [AddCommGroup V] [TopologicalSpace V]
    (F : ℤ →+ AddAut V) {M X : Set V} (hf : Set.MapsTo (F 1) M M)
    (N : ℕ) (a : V) (hc : Continuous (F (N : ℤ)))
    (ho : ∀ c : ℕ, {w | w - F (N : ℤ) a ∈ F (c : ℤ) '' M} ∈ 𝓝[M] (F (N : ℤ) a))
    (H : ι → ℕ → MvPowerSeries σ k) (Z : V → σ → PowerSeries k)
    (hz : ∀ v ∈ M, ∀ s, PowerSeries.constantCoeff (Z v s) = 0)
    (hs : ∀ v ∈ M, ∀ d : ℕ, Z (F (d : ℤ) v) = fun s => Z v s ^ (Fintype.card k ^ d))
    (he : ∀ v ∈ M, ∀ m : ℕ, a + F (-(N : ℤ) - m) v ∈ X ↔
      ∀ r, evalAt (PowerSeries.X ^ (Fintype.card k ^ m)) (H r) (Z v) = 0) :
    {x | ∀ j : ℤ, a + F j (x - a) ∈ X} ∈ 𝓝[{x | x ∈ X ∧ F (N : ℤ) x ∈ M}] a :=
  sec4_1_bounded_chart_proof F hf N a hc ho H Z hz hs he

/-- §4.2, unbounded depth, from Lemma 2.1: the remainder statement (9). Fix `y ∈ M`. Assume `F M ⊆ M`, a finite family of equations and a finite tuple of coordinates with zero constant terms. The
equations `H` of `X` are written in the chart of (7): the tuple `Z n v` holds the old parameter
`U = t^{q^n}` and the formal coordinates of `v ∈ M`, and `F` acts on it by the `q`-th power.
Suppose `F^{-n} v ∈ X` is tested by `H` at `t = 0`, and `F^{-n} v + F^{m-n} y ∈ X` by `H` at
`t^{q^m}` (since `y(t^{q^m}) = F^m y`). Then there is `c > 0` such that for `n ≥ c` and `x ∈ X`
with `F^n x - y ∈ F^c M`, the remainder `u = x - F^{-n} y` satisfies `u ∈ X` and `u + F^j y ∈ X`
for all `j ∈ ℤ`. -/
theorem sec4_2_unbounded_chart {k σ ι V : Type*} [Field k] [Fintype k]
    [Finite σ] [Finite ι] [AddCommGroup V]
    (F : ℤ →+ AddAut V) {M X : Set V} (hf : Set.MapsTo (F 1) M M)
    (y : V) (H : ι → ℕ → MvPowerSeries σ k) (Z : ℕ → V → σ → PowerSeries k)
    (hz : ∀ n, ∀ v ∈ M, ∀ s, PowerSeries.constantCoeff (Z n v s) = 0)
    (hs : ∀ n, ∀ v ∈ M, ∀ d : ℕ,
      Z (n + d) (F (d : ℤ) v) = fun s => Z n v s ^ (Fintype.card k ^ d))
    (he₀ : ∀ n : ℕ, ∀ v ∈ M, F (-(n : ℤ)) v ∈ X ↔ ∀ r, evalAt 0 (H r) (Z n v) = 0)
    (he : ∀ n : ℕ, ∀ v ∈ M, ∀ m : ℕ,
      F (-(n : ℤ)) v + F ((m : ℤ) - n) y ∈ X ↔
      ∀ r, evalAt (PowerSeries.X ^ (Fintype.card k ^ m)) (H r) (Z n v) = 0) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, c ≤ n → ∀ x ∈ X,
      F (n : ℤ) x - y ∈ F (c : ℤ) '' M → x - F (-(n : ℤ)) y ∈ X ∧
        ∀ j : ℤ, x - F (-(n : ℤ)) y + F j y ∈ X :=
  sec4_2_unbounded_chart_proof F hf y H Z hz hs he₀ he

/-- §4, proof of Theorem B: the reduction from the local separation steps to (4). Here `V` is the
union `⋃_n F^{-n} M` of (3) (every `x` has `F^n x ∈ M`), `F j` is the `j`-th power of the
Frobenius automorphism, and `P` is the family of traces `X(K̄) ∩ V` of closed subvarieties.
Assumed, as established in §§3–4 of the paper: `P` is noetherian and contains each
`X_y ∩ V = {u ∈ X : u + F^j y ∈ X for all j}`; `F M ⊆ M`; `M` is compact and each `y + F^c M` is
a neighbourhood of `y` in `M` (§3.1); `X ∩ F^{-N} M` is compact and, at bounded depth, each point
`a` has a neighbourhood in it on which `a + F^j (x - a) ∈ X` for all `j` (§4.1, from Lemma 2.1);
and, at unbounded depth, the remainder statement (9) holds (§4.2, from Lemma 2.1). These two
local inputs are derived from equations in formal coordinates by `sec4_1_bounded_chart` and
`sec4_2_unbounded_chart`. Conclusion
(4): the trace is a finite union of translates `a + T_a` with `F(T_a) = T_a`. -/
theorem theorem_B_reduction {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    (F : ℤ →+ AddAut V) {M : Set V} {P : Set (Set V)}
    (wf : P.WellFoundedOn (· ⊂ ·))
    (hcut : ∀ X ∈ P, ∀ y, {u | u ∈ X ∧ ∀ j : ℤ, u + F j y ∈ X} ∈ P)
    (hf : Set.MapsTo (F 1) M M) (hexh : ∀ x : V, ∃ n : ℕ, F (n : ℤ) x ∈ M)
    (hK : IsCompact M) (ho : ∀ y ∈ M, ∀ c : ℕ, {w | w - y ∈ F (c : ℤ) '' M} ∈ 𝓝[M] y)
    (hlev : ∀ X ∈ P, ∀ N : ℕ, IsCompact {x | x ∈ X ∧ F (N : ℤ) x ∈ M})
    (hl : ∀ X ∈ P, ∀ N : ℕ, ∀ a ∈ X, F (N : ℤ) a ∈ M →
      {x | ∀ j : ℤ, a + F j (x - a) ∈ X} ∈ 𝓝[{x | x ∈ X ∧ F (N : ℤ) x ∈ M}] a)
    (hd : ∀ X ∈ P, ∀ y ∈ M, ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, c ≤ n → ∀ x ∈ X,
      F (n : ℤ) x - y ∈ F (c : ℤ) '' M → x - F (-(n : ℤ)) y ∈ X ∧
        ∀ j : ℤ, x - F (-(n : ℤ)) y + F j y ∈ X)
    (X : Set V) (hX : X ∈ P) :
    ∃ A : Set V, A.Finite ∧ ∃ T : V → Set V, (∀ a ∈ A, F 1 '' T a = T a) ∧
      X = ⋃ a ∈ A, (a + ·) '' T a :=
  theorem_B_reduction_proof F wf hcut hf hexh hK ho hlev hl hd X hX

/-- §§3–4, Theorem B from formal coordinates. With `V`, `F`, `M` and the family `P` of traces as
in `theorem_B_reduction`, assume: `P` is noetherian, closed under `X ↦ X_y ∩ V`, and consists of
closed sets; each `F^j` is continuous; `M` is compact and each `y + F^c M` is a neighbourhood of
`y` in `M`; and, for each trace, membership is tested by finitely many series over `𝔽_q` in formal
coordinates on which `F` acts by the `q`-th power, both in the chart about each centre (§4.1) and
in the chart (7) about each `y ∈ M` (§4.2). Then every trace is a finite union of translates
`a + T_a` with `F(T_a) = T_a`, which is (4). The existence of such coordinates and equations for a
semiabelian variety, the compactness and the noetherian property are the geometric inputs. -/
theorem theorem_B_from_charts {k V : Type*} [Field k] [Fintype k]
    [AddCommGroup V] [TopologicalSpace V]
    (F : ℤ →+ AddAut V) {M : Set V} {P : Set (Set V)}
    (wf : P.WellFoundedOn (· ⊂ ·))
    (hcut : ∀ Y ∈ P, ∀ y, {u | u ∈ Y ∧ ∀ j : ℤ, u + F j y ∈ Y} ∈ P)
    (hf : Set.MapsTo (F 1) M M) (hexh : ∀ x : V, ∃ n : ℕ, F (n : ℤ) x ∈ M)
    (hK : IsCompact M) (ho : ∀ y ∈ M, ∀ c : ℕ, {w | w - y ∈ F (c : ℤ) '' M} ∈ 𝓝[M] y)
    (hclosed : ∀ Y ∈ P, IsClosed Y) (hc : ∀ j : ℤ, Continuous (F j))
    (hb : ∀ Y ∈ P, ∀ N : ℕ, ∀ a ∈ Y, F (N : ℤ) a ∈ M →
      ∃ d l : ℕ, ∃ H : Fin l → ℕ → MvPowerSeries (Fin d) k, ∃ Z : V → Fin d → PowerSeries k,
        (∀ v ∈ M, ∀ s, PowerSeries.constantCoeff (Z v s) = 0) ∧
        (∀ v ∈ M, ∀ e : ℕ, Z (F (e : ℤ) v) = fun s => Z v s ^ (Fintype.card k ^ e)) ∧
        (∀ v ∈ M, ∀ m : ℕ, a + F (-(N : ℤ) - m) v ∈ Y ↔
          ∀ r, evalAt (PowerSeries.X ^ (Fintype.card k ^ m)) (H r) (Z v) = 0))
    (hu : ∀ Y ∈ P, ∀ y ∈ M, ∃ d l : ℕ, ∃ H : Fin l → ℕ → MvPowerSeries (Fin d) k,
      ∃ Z : ℕ → V → Fin d → PowerSeries k,
        (∀ n, ∀ v ∈ M, ∀ s, PowerSeries.constantCoeff (Z n v s) = 0) ∧
        (∀ n, ∀ v ∈ M, ∀ e : ℕ,
          Z (n + e) (F (e : ℤ) v) = fun s => Z n v s ^ (Fintype.card k ^ e)) ∧
        (∀ n : ℕ, ∀ v ∈ M, F (-(n : ℤ)) v ∈ Y ↔ ∀ r, evalAt 0 (H r) (Z n v) = 0) ∧
        (∀ n : ℕ, ∀ v ∈ M, ∀ m : ℕ,
          F (-(n : ℤ)) v + F ((m : ℤ) - n) y ∈ Y ↔
          ∀ r, evalAt (PowerSeries.X ^ (Fintype.card k ^ m)) (H r) (Z n v) = 0))
    (X : Set V) (hX : X ∈ P) :
    ∃ A : Set V, A.Finite ∧ ∃ T : V → Set V, (∀ a ∈ A, F 1 '' T a = T a) ∧
      X = ⋃ a ∈ A, (a + ·) '' T a :=
  theorem_B_from_charts_proof F wf hcut hf hexh hK ho hclosed hc hb hu X hX

open scoped PowerSeries.WithPiTopology in
/-- §3, Theorem B as stated. In the local setup `Λ` of §3 (`LocalModel`: `𝒢/k[[t]]` with
constant formal completion, `k = 𝔽_q`), let `M ⊆ 𝒫(R)` be a compact finitely generated
`ℤ_p`-module with `F M ⊆ M` (compact for the `t`-adic topology on coordinates) and
`V = ⋃_n F^{-n} M` as in (3). For every closed subvariety `X` of `G_{K̄}` there are finitely
many `a_i ∈ V` and sets `T_i ⊆ V` with `F(T_i) = T_i` such that
`X(K̄) ∩ V = ⋃_i (a_i + T_i)`, which is (4). -/
theorem theorem_B {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt]
    (Λ : LocalModel p k Pt)
    (M : Submodule ℤ_[p] Λ.FP) (hMR : M ≤ Λ.PR) (hMfg : M.FG)
    (hFM : ∀ x ∈ M, Λ.frob x ∈ M) (hMc : IsCompact (Λ.coord '' (M : Set Λ.FP)))
    (X : Set Pt) (hX : IsClosed X) :
    ∃ A : Set Λ.FP, A.Finite ∧ A ⊆ Λ.V M ∧ ∃ T : Λ.FP → Set Λ.FP,
      (∀ a ∈ A, T a ⊆ Λ.V M ∧ Λ.frob '' T a = T a) ∧
      {x | x ∈ Λ.V M ∧ Λ.emb x ∈ X} = ⋃ a ∈ A, (a + ·) '' T a :=
  theorem_B_proof Λ M hMR hMfg hFM hMc X hX

/-! ## §5 Passing from invariant sets to special subvarieties -/

/-- §5, proof of Lemma 5.1 (density of prime-to-`p` torsion). For `ℓ ≥ 2`, counting `ℓ^m`-torsion shows that if a
subgroup with torus rank `t' ≤ t` and abelian dimension `g' ≤ g` and a bounded number `c` of
components contains all `ℓ^{m(t + 2g)}` points of `ℓ^m`-torsion for every `m`, then `t' = t` and
`g' = g`. -/
theorem sec5_1_torsion_count (ℓ t g t' g' c : ℕ) (hℓ : 2 ≤ ℓ) (ht : t' ≤ t) (hg : g' ≤ g)
    (hcount : ∀ m : ℕ, ℓ ^ (m * (t + 2 * g)) ≤ c * ℓ ^ (m * (t' + 2 * g'))) :
    t' = t ∧ g' = g :=
  sec5_1_torsion_count_proof ℓ t g t' g' c hℓ ht hg hcount

/-- §5.1, proof of Lemma 5.2. For `P(U) = U^l + ∑_{i<l} b_i U^i` (`l = n + 1`), the integer matrix
of `D(z_0, …, z_{l-1}) = (z_1, …, z_{l-1}, -∑ [b_i] z_i)` has determinant `(-1)^l b_0` and
satisfies `P(D) = 0`. -/
theorem lemma_5_2_companion {n : ℕ} (b : Fin (n + 1) → ℤ) :
    (companionD b).det = (-1) ^ (n + 1) * b 0 ∧
      aeval (companionD b) (X ^ (n + 1) + ∑ i : Fin (n + 1), C (b i) * X ^ (i : ℕ)) = 0 :=
  lemma_5_2_companion_proof b

/-- §5.1, proof of Lemma 5.2 (Bézout with `U^r - 1`). For `r > 0`, if no complex `r`-th root of unity is a
root of `P ∈ ℤ[U]`, then a nonzero integer is a `ℤ[U]`-combination of `P` and `U^r - 1`. -/
theorem lemma_5_2_bezout (P : ℤ[X]) (r : ℕ) (hr : 0 < r)
    (hP : ∀ ζ : ℂ, ζ ^ r = 1 → aeval ζ P ≠ 0) :
    ∃ (A B : ℤ[X]) (n : ℤ), n ≠ 0 ∧ A * P + B * (X ^ r - 1) = C n :=
  lemma_5_2_bezout_proof P r hr hP

/-- §5, Lemma 5.1 (except base change, which is stated with Proposition 6.1). For semiabelian
varieties over an algebraically closed field of characteristic `p > 0`, take all subvarieties to be closed and irreducible, including both summands. A subvariety is special `(1)` iff some
translate contains a Zariski-dense set of torsion points; specialness passes to the closure of a
homomorphic image and to the closure of a sum of two special subvarieties, and holds for an
irreducible subvariety iff it holds for the closure of its image under an isogeny. The clauses
are proved from the cited results in `SAWorld.Cited` ([PR Thm. 3.6(b)] and [Z Thm. 3.10], in
their own terms) and the standard facts of `SAWorld`, by the paper's argument. -/
theorem lemma_5_1 {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
    (W : SAWorld p L) (hW : W.Cited) :
    (∀ G (X : Set (W.Pt G)), IsClosed X → IsIrreducible X →
      (W.IsSpecial X ↔ W.HasDenseTorsionTranslate X)) ∧
    (∀ G H (f : W.Hom G H) (X : Set (W.Pt G)), IsClosed X → IsIrreducible X → W.IsSpecial X →
      W.IsSpecial (closure (W.hom f '' X))) ∧
    (∀ G (X Y : Set (W.Pt G)), IsClosed X → IsIrreducible X → W.IsSpecial X → IsClosed Y →
      IsIrreducible Y → W.IsSpecial Y → W.IsSpecial (closure (Set.image2 (· + ·) X Y))) ∧
    (∀ G H (f : W.Hom G H), W.IsIsogeny f → ∀ X : Set (W.Pt G), IsClosed X → IsIrreducible X →
      (W.IsSpecial X ↔ W.IsSpecial (closure (W.hom f '' X)))) :=
  lemma_5_1_proof W hW

open scoped PowerSeries.WithPiTopology in
/-- §5.1, Lemma 5.2. Given `W.Cited`, in Theorem B, with `G_{K̄}` a semiabelian variety of the world `W` over
`K̄` and `F` killed by a good polynomial (§3.1: the argument of [Z Prop. 4.16(i)] with
[GM Fact 3.1]; `LocalModel.exists_goodPoly_of_embedding` gives such a polynomial from an injective
`F`-equivariant embedding into the special fibre and GM's annihilator): if `X` is irreducible and
`X(K̄) ∩ V` is Zariski dense in `X`, then `X` is special. (The paper notes this already follows
from [Z Thm. 3.10]; that is the route taken.) -/
theorem lemma_5_2 {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω p]
    (W : SAWorld p Ω) (hW : W.Cited) (G : W.Obj) (Λ : LocalModel p k (W.Pt G))
    (hP : ∃ P : ℤ[X], IsGoodPoly P ∧ aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0)
    (M : Submodule ℤ_[p] Λ.FP) (hMR : M ≤ Λ.PR) (hMfg : M.FG)
    (hFM : ∀ x ∈ M, Λ.frob x ∈ M) (hMc : IsCompact (Λ.coord '' (M : Set Λ.FP)))
    (X : Set (W.Pt G)) (hX : IsClosed X) (hXi : IsIrreducible X)
    (hd : X ⊆ closure (X ∩ Λ.emb '' Λ.V M)) : W.IsSpecial X :=
  lemma_5_2_proof W hW G Λ hP M hMR hMfg hFM hMc X hX hXi hd

/-! ## §6 The ordinary formal group -/

/-- §6.1, Proposition 6.1. Let `K₀ ⊆ L` be finitely generated over `𝔽_p` and `Γ ⊆ G(K₀^perf)`
of finite rank, with `G` and `X` defined over `K₀` and satisfying the hypotheses of Theorem A over
`L`. If `Γ ∩ X` is dense in `X`, then `X` is special. -/
theorem prop_6_1 {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
    (W : SAWorld p L) (hW : W.Cited) (Ar : W.Arith) (hloc : W.CitedLocal Ar) (G : W.Obj)
    (hG : W.InClass G) (K₀ : Subfield L) (hK₀ : SubfieldFG K₀) (hGK : Ar.DefOver K₀ G)
    (Γ : AddSubgroup (W.Pt G)) (hΓ : FiniteRank Γ) (hΓK : Γ ≤ Ar.Rat (perfSub K₀) G)
    (X : Set (W.Pt G)) (hX : X ∈ Ar.ClosedOver K₀ G) (hXi : IsIrreducible X)
    (hd : X ⊆ closure (X ∩ Γ)) : W.IsSpecial X :=
  prop_6_1_proof W hW Ar hloc G hG K₀ hK₀ hGK Γ hΓ hΓK X hX hXi hd

/-- §5, Lemma 5.1. Given `Cited` in both worlds and `BaseChange`, a closed irreducible X is special if and only if the closure of its image is special [Z, Lemma 3.4]. -/
theorem lemma_5_1_baseChange {p : ℕ} [Fact p.Prime] {L L' : Type} [Field L] [IsAlgClosed L]
    [CharP L p] [Field L'] [IsAlgClosed L'] [CharP L' p] (W : SAWorld p L) (W' : SAWorld p L')
    (hW : W.Cited) (hW' : W'.Cited) (β : W.BaseChange W') (G : W.Obj) (X : Set (W.Pt G))
    (hX : IsClosed X)
    (hXi : IsIrreducible X) : W.IsSpecial X ↔ W'.IsSpecial (closure (β.pt G '' X)) :=
  lemma_5_1_baseChange_proof W W' hW hW' β G X hX hXi

/-! ## §7 Removing the field restriction -/

/-- §7, proof of Lemma 7.1. Use the dimension and geometric `p`-rank of the abelian quotient. If the sums of the ranks and dimensions agree and each rank is at most the corresponding dimension, both factors are ordinary. -/
theorem lemma_7_1_rank_split (r₁ r₂ d₁ d₂ : ℕ) (h₁ : r₁ ≤ d₁) (h₂ : r₂ ≤ d₂)
    (h : r₁ + r₂ = d₁ + d₂) : r₁ = d₁ ∧ r₂ = d₂ :=
  lemma_7_1_rank_split_proof r₁ r₂ d₁ d₂ h₁ h₂ h

/-- §7, Lemma 7.1. Every semiabelian quotient of a group in the class of Theorem A (isogenous to
an ordinary semiabelian variety times a constant one) is again in that class. -/
theorem lemma_7_1 {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
    (W : SAWorld p L) {G Q : W.Obj} (hG : W.InClass G) (q : W.Hom G Q)
    (hq : Function.Surjective (W.hom q)) : W.InClass Q :=
  lemma_7_1_proof W hG q hq

/-- §7.1. Over a perfect field `K_*` inside an algebraically closed `L` (not necessarily algebraic
over `K_*`), an element algebraic over `K_*` with at most `b` distinct conjugates under
`Aut(L/K_*)` has degree at most `b`: `[K_*(a) : K_*] ≤ b` by perfectness. -/
theorem sec7_1_perfect_degree {K L : Type*} [Field K] [PerfectField K] [Field L] [IsAlgClosed L]
    [Algebra K L] (x : L) (hx : IsAlgebraic K x) (b : ℕ)
    (hb : (Set.range fun σ : L ≃ₐ[K] L => σ x).encard ≤ b) :
    Module.finrank K K⟮x⟯ ≤ b :=
  sec7_1_perfect_degree_proof x hx b hb

/-- §7.1, for points. Over a perfect field `K_*` inside an algebraically closed `L` (not
necessarily algebraic over `K_*`), a point given by finitely many coordinates `x_i` algebraic
over `K_*`, with at most `b` distinct conjugate points `(σ x_i)_i` under `Aut(L/K_*)`, has field
`K_*(x)` of degree at most `b`: `[K_*(a) : K_*] ≤ b` for `a` in an affine chart. For torsion points of a group defined over the base field in
`SAWorld` this gives `Arith.finrank_ptField_le_orbit`, used in the proof of Theorem A. -/
theorem sec7_1_tuple_degree {K L ι : Type*} [Field K] [PerfectField K] [Field L] [IsAlgClosed L]
    [Algebra K L] [Finite ι] (x : ι → L) (hx : ∀ i, IsAlgebraic K (x i)) (b : ℕ)
    (hb : (Set.range fun σ : L ≃ₐ[K] L => fun i => σ (x i)).encard ≤ b) :
    Module.finrank K (IntermediateField.adjoin K (Set.range x)) ≤ b :=
  sec7_1_tuple_degree_proof x hx b hb

/-- §7.1. If `K_*(a)` and `K_*(σ a)` have degree at most `b`, the field they generate, which
contains the difference `σ a - a`, has degree at most `b^2 < b^2 + 1` over `K_*`. Stated for
intermediate fields. The proof of Theorem A takes another route to the same bound: it bounds the
conjugates of the difference by ordered pairs of conjugates of the two points. -/
theorem sec7_1_compositum_degree {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E₁ E₂ : IntermediateField K L) [FiniteDimensional K E₁] [FiniteDimensional K E₂] (b : ℕ)
    (h₁ : Module.finrank K E₁ ≤ b) (h₂ : Module.finrank K E₂ ≤ b) :
    Module.finrank K ↥(E₁ ⊔ E₂) ≤ b ^ 2 ∧ b ^ 2 < b ^ 2 + 1 :=
  sec7_1_compositum_degree_proof E₁ E₂ b h₁ h₂

end OrdinaryML
