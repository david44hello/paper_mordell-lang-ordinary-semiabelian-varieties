-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import OrdinaryML.World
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
# Comparator Challenge Statements

One theorem per claim of the paper
*Full Mordell–Lang for ordinary semiabelian varieties in positive characteristic*.
Each docstring names the section of the paper. Lean's library has no semiabelian varieties,
isogenies or formal groups in several variables, so Theorems A and B, Proposition 6.1 and
Lemmas 5.1, 5.2 and 7.1 are stated over interfaces whose fields are standard facts or cited
results, each in its source's own terms (`Defs.lean`: the local setup `LocalModel`;
`World.lean`: `SAWorld`, `Arith`, `GeomSec7`, `Cited`, `CitedSec7`, `CitedLocal`, `BaseChange`).
They are proved for every model of those interfaces: the main results are proved given the listed
standard and cited inputs, and no deduction of the paper is assumed. Some proofs follow different
routes from the printed ones (`WHAT_TO_READ.md`). The algebraic steps are also stated separately,
in the generality in which the paper uses them. `CLAIM_MAP.tsv` maps each claim to its theorem and
inputs.
-/

@[expose] public section

open Polynomial IntermediateField Topology

namespace OrdinaryML

/-! ## §1 The finite-rank problem -/

theorem theorem_A {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
    (W : SAWorld p L) (hW : W.Cited) (Ar : W.Arith) (hloc : W.CitedLocal Ar)
    (h7 : W.CitedSec7 Ar) (hg : W.GeomSec7) (G : W.Obj) (hG : W.InClass G)
    (Γ : AddSubgroup (W.Pt G)) (hΓ : FiniteRank Γ) (X : Set (W.Pt G)) (hX : IsClosed X)
    (hXi : IsIrreducible X) (hd : X ⊆ closure (X ∩ Γ)) : W.IsSpecial X := by
  sorry

theorem sec1_finiteRank_iff {A : Type*} [AddCommGroup A] (Γ : AddSubgroup A) :
    FiniteRank Γ ↔ ∃ Γ₀ : AddSubgroup A, Γ₀.FG ∧ ∀ x ∈ Γ, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Γ₀ := by
  sorry

/-! ## §2 Separating the coefficient variable -/

theorem lemma_2_1 {k σ ι : Type*} [CommRing k] [IsNoetherianRing k] [Finite σ] [Finite ι]
    (H : ι → ℕ → MvPowerSeries σ k) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (Q : ℕ) (hQ : Q ≠ 0), b < Q → ∀ w : σ → PowerSeries k,
      (∀ s, PowerSeries.constantCoeff (w s) = 0) → ∀ r : ι,
        evalAt PowerSeries.X (H r) (fun s => PowerSeries.expand Q hQ (w s)) = 0 →
          (∀ i, MvPowerSeries.subst (fun s => PowerSeries.expand Q hQ (w s)) (H r i) = 0) ∧
          ∀ u : PowerSeries k, PowerSeries.constantCoeff u = 0 →
            evalAt u (H r) (fun s => PowerSeries.expand Q hQ (w s)) = 0 := by
  sorry

theorem sec2_frobenius_persistence {k σ : Type*} [Field k] [Fintype k] [Finite σ]
    (f : MvPowerSeries σ k) (z : σ → PowerSeries k)
    (hz : ∀ s, PowerSeries.constantCoeff (z s) = 0) (m : ℕ) :
    MvPowerSeries.subst (fun s => z s ^ (Fintype.card k ^ m)) f = 0 ↔
      MvPowerSeries.subst z f = 0 := by
  sorry

/-! ## §3 The local theorem -/

theorem sec3_1_division_hull {p : ℕ} [Fact p.Prime] {P : Type*} [AddCommGroup P]
    [Module ℤ_[p] P] (htf : ∀ (m : ℤ) (x : P), m ≠ 0 → m • x = 0 → x = 0)
    (F : P ≃ₗ[ℤ_[p]] P) (M : Submodule ℤ_[p] P)
    (h5 : ∀ a : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x ∈ M, ∃ y ∈ M,
      (F ^ n) x = (p : ℤ_[p]) ^ a • y)
    (hidx : ∀ n : ℕ, ∃ e : ℕ, ∀ x ∈ M, ∃ y ∈ M, (p : ℤ_[p]) ^ e • x = (F ^ n) y) (x : P) :
    (∃ n : ℕ, (F ^ n) x ∈ M) ↔ ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ M := by
  sorry

theorem sec3_1_frobenius_polynomial (q l : ℕ) (hq : 2 ≤ q) (hl : 1 ≤ l) (P₁ : ℤ[X])
    (hP₁ : P₁.Monic) (hroots : ∀ z : ℂ, aeval z P₁ = 0 → ‖z‖ ^ 2 = q) :
    (P₁ * (X ^ l - C ((q : ℤ) ^ l))).Monic ∧ (P₁ * (X ^ l - C ((q : ℤ) ^ l))).coeff 0 ≠ 0 ∧
      ∀ ζ : ℂ, (∃ r : ℕ, 0 < r ∧ ζ ^ r = 1) → aeval ζ (P₁ * (X ^ l - C ((q : ℤ) ^ l))) ≠ 0 := by
  sorry

/-! ## §4 Proof of the local decomposition -/

theorem sec4_minimal_depth {P : Type*} [AddCommGroup P] (F : P ≃+ P) (M S : AddSubgroup P)
    (hS : ∀ s, s ∈ S ↔ F s ∈ S) (x s : P) (hs : s ∈ S) (n : ℕ) (hn : 0 < n)
    (hxs : (⇑F)^[n] (x - s) ∈ M) (hmin : ∀ n' < n, ∀ s' ∈ S, (⇑F)^[n'] (x - s') ∉ M) :
    ∀ v ∈ M, ∀ s' ∈ S, (⇑F)^[n] (x - s) ≠ F v + s' := by
  sorry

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
    {x | ∀ j : ℤ, a + F j (x - a) ∈ X} ∈ 𝓝[{x | x ∈ X ∧ F (N : ℤ) x ∈ M}] a := by
  sorry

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
        ∀ j : ℤ, x - F (-(n : ℤ)) y + F j y ∈ X := by
  sorry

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
      X = ⋃ a ∈ A, (a + ·) '' T a := by
  sorry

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
      X = ⋃ a ∈ A, (a + ·) '' T a := by
  sorry

open scoped PowerSeries.WithPiTopology in
theorem theorem_B {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt]
    (Λ : LocalModel p k Pt)
    (M : Submodule ℤ_[p] Λ.FP) (hMR : M ≤ Λ.PR) (hMfg : M.FG)
    (hFM : ∀ x ∈ M, Λ.frob x ∈ M) (hMc : IsCompact (Λ.coord '' (M : Set Λ.FP)))
    (X : Set Pt) (hX : IsClosed X) :
    ∃ A : Set Λ.FP, A.Finite ∧ A ⊆ Λ.V M ∧ ∃ T : Λ.FP → Set Λ.FP,
      (∀ a ∈ A, T a ⊆ Λ.V M ∧ Λ.frob '' T a = T a) ∧
      {x | x ∈ Λ.V M ∧ Λ.emb x ∈ X} = ⋃ a ∈ A, (a + ·) '' T a := by
  sorry

/-! ## §5 Passing from invariant sets to special subvarieties -/

theorem sec5_1_torsion_count (ℓ t g t' g' c : ℕ) (hℓ : 2 ≤ ℓ) (ht : t' ≤ t) (hg : g' ≤ g)
    (hcount : ∀ m : ℕ, ℓ ^ (m * (t + 2 * g)) ≤ c * ℓ ^ (m * (t' + 2 * g'))) :
    t' = t ∧ g' = g := by
  sorry

theorem lemma_5_2_companion {n : ℕ} (b : Fin (n + 1) → ℤ) :
    (companionD b).det = (-1) ^ (n + 1) * b 0 ∧
      aeval (companionD b) (X ^ (n + 1) + ∑ i : Fin (n + 1), C (b i) * X ^ (i : ℕ)) = 0 := by
  sorry

theorem lemma_5_2_bezout (P : ℤ[X]) (r : ℕ) (hr : 0 < r)
    (hP : ∀ ζ : ℂ, ζ ^ r = 1 → aeval ζ P ≠ 0) :
    ∃ (A B : ℤ[X]) (n : ℤ), n ≠ 0 ∧ A * P + B * (X ^ r - 1) = C n := by
  sorry

theorem lemma_5_1 {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
    (W : SAWorld p L) (hW : W.Cited) :
    (∀ G (X : Set (W.Pt G)), IsClosed X → IsIrreducible X →
      (W.IsSpecial X ↔ W.HasDenseTorsionTranslate X)) ∧
    (∀ G H (f : W.Hom G H) (X : Set (W.Pt G)), IsClosed X → IsIrreducible X → W.IsSpecial X →
      W.IsSpecial (closure (W.hom f '' X))) ∧
    (∀ G (X Y : Set (W.Pt G)), IsClosed X → IsIrreducible X → W.IsSpecial X → IsClosed Y →
      IsIrreducible Y → W.IsSpecial Y → W.IsSpecial (closure (Set.image2 (· + ·) X Y))) ∧
    (∀ G H (f : W.Hom G H), W.IsIsogeny f → ∀ X : Set (W.Pt G), IsClosed X → IsIrreducible X →
      (W.IsSpecial X ↔ W.IsSpecial (closure (W.hom f '' X)))) := by
  sorry

open scoped PowerSeries.WithPiTopology in
theorem lemma_5_2 {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω p]
    (W : SAWorld p Ω) (hW : W.Cited) (G : W.Obj) (Λ : LocalModel p k (W.Pt G))
    (hP : ∃ P : ℤ[X], IsGoodPoly P ∧ aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0)
    (M : Submodule ℤ_[p] Λ.FP) (hMR : M ≤ Λ.PR) (hMfg : M.FG)
    (hFM : ∀ x ∈ M, Λ.frob x ∈ M) (hMc : IsCompact (Λ.coord '' (M : Set Λ.FP)))
    (X : Set (W.Pt G)) (hX : IsClosed X) (hXi : IsIrreducible X)
    (hd : X ⊆ closure (X ∩ Λ.emb '' Λ.V M)) : W.IsSpecial X := by
  sorry

/-! ## §6 The ordinary formal group -/

theorem prop_6_1 {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
    (W : SAWorld p L) (hW : W.Cited) (Ar : W.Arith) (hloc : W.CitedLocal Ar) (G : W.Obj)
    (hG : W.InClass G) (K₀ : Subfield L) (hK₀ : SubfieldFG K₀) (hGK : Ar.DefOver K₀ G)
    (Γ : AddSubgroup (W.Pt G)) (hΓ : FiniteRank Γ) (hΓK : Γ ≤ Ar.Rat (perfSub K₀) G)
    (X : Set (W.Pt G)) (hX : X ∈ Ar.ClosedOver K₀ G) (hXi : IsIrreducible X)
    (hd : X ⊆ closure (X ∩ Γ)) : W.IsSpecial X := by
  sorry

theorem lemma_5_1_baseChange {p : ℕ} [Fact p.Prime] {L L' : Type} [Field L] [IsAlgClosed L]
    [CharP L p] [Field L'] [IsAlgClosed L'] [CharP L' p] (W : SAWorld p L) (W' : SAWorld p L')
    (hW : W.Cited) (hW' : W'.Cited) (β : W.BaseChange W') (G : W.Obj) (X : Set (W.Pt G))
    (hX : IsClosed X)
    (hXi : IsIrreducible X) : W.IsSpecial X ↔ W'.IsSpecial (closure (β.pt G '' X)) := by
  sorry

/-! ## §7 Removing the field restriction -/

theorem lemma_7_1_rank_split (r₁ r₂ d₁ d₂ : ℕ) (h₁ : r₁ ≤ d₁) (h₂ : r₂ ≤ d₂)
    (h : r₁ + r₂ = d₁ + d₂) : r₁ = d₁ ∧ r₂ = d₂ := by
  sorry

theorem lemma_7_1 {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
    (W : SAWorld p L) {G Q : W.Obj} (hG : W.InClass G) (q : W.Hom G Q)
    (hq : Function.Surjective (W.hom q)) : W.InClass Q := by
  sorry

theorem sec7_1_perfect_degree {K L : Type*} [Field K] [PerfectField K] [Field L] [IsAlgClosed L]
    [Algebra K L] (x : L) (hx : IsAlgebraic K x) (b : ℕ)
    (hb : (Set.range fun σ : L ≃ₐ[K] L => σ x).encard ≤ b) :
    Module.finrank K K⟮x⟯ ≤ b := by
  sorry

theorem sec7_1_tuple_degree {K L ι : Type*} [Field K] [PerfectField K] [Field L] [IsAlgClosed L]
    [Algebra K L] [Finite ι] (x : ι → L) (hx : ∀ i, IsAlgebraic K (x i)) (b : ℕ)
    (hb : (Set.range fun σ : L ≃ₐ[K] L => fun i => σ (x i)).encard ≤ b) :
    Module.finrank K (IntermediateField.adjoin K (Set.range x)) ≤ b := by
  sorry

theorem sec7_1_compositum_degree {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E₁ E₂ : IntermediateField K L) [FiniteDimensional K E₁] [FiniteDimensional K E₂] (b : ℕ)
    (h₁ : Module.finrank K E₁ ≤ b) (h₂ : Module.finrank K E₂ ≤ b) :
    Module.finrank K ↥(E₁ ⊔ E₂) ≤ b ^ 2 ∧ b ^ 2 < b ^ 2 + 1 := by
  sorry

end OrdinaryML
