-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Proofs.Series
public import OrdinaryML.Proofs.Orbit

/-! # Theorem B from formal coordinates

Composes the two chart rows with the reduction of §4. -/

open Topology
namespace OrdinaryML

/-- Finite-level chart criterion for the bilateral decomposition. The closed
traces use the ambient topology only for compactness. Their Noetherian
ordering, the integral neighbourhoods and the two systems of equations are
explicit hypotheses. The orbit conditions are consequences of these data. -/
public theorem theorem_B_from_charts_proof {k V : Type*} [Field k] [Fintype k]
    [AddCommGroup V] [TopologicalSpace V]
    (F : ℤ →+ AddAut V) {M : Set V} {P : Set (Set V)}
    (wf : P.WellFoundedOn (· ⊂ ·))
    (hcut : ∀ S ∈ P, ∀ y, {u | u ∈ S ∧ ∀ j : ℤ, u + F j y ∈ S} ∈ P)
    (hf : Set.MapsTo (F 1) M M) (hexh : ∀ x : V, ∃ n : ℕ, F (n : ℤ) x ∈ M)
    (hK : IsCompact M) (ho : ∀ y ∈ M, ∀ c : ℕ, {w | w - y ∈ F (c : ℤ) '' M} ∈ 𝓝[M] y)
    (hclosed : ∀ S ∈ P, IsClosed S) (hc : ∀ j : ℤ, Continuous (F j))
    (hb : ∀ S ∈ P, ∀ N : ℕ, ∀ a ∈ S, F (N : ℤ) a ∈ M →
      ∃ d l : ℕ, ∃ H : Fin l → ℕ → MvPowerSeries (Fin d) k, ∃ Z : V → Fin d → PowerSeries k,
        (∀ v ∈ M, ∀ s, PowerSeries.constantCoeff (Z v s) = 0) ∧
        (∀ v ∈ M, ∀ e : ℕ, Z (F (e : ℤ) v) = fun s => Z v s ^ (Fintype.card k ^ e)) ∧
        (∀ v ∈ M, ∀ m : ℕ, a + F (-(N : ℤ) - m) v ∈ S ↔
          ∀ r, evalAt (PowerSeries.X ^ (Fintype.card k ^ m)) (H r) (Z v) = 0))
    (hu : ∀ S ∈ P, ∀ y ∈ M, ∃ d l : ℕ, ∃ H : Fin l → ℕ → MvPowerSeries (Fin d) k,
      ∃ Z : ℕ → V → Fin d → PowerSeries k,
        (∀ n, ∀ v ∈ M, ∀ s, PowerSeries.constantCoeff (Z n v s) = 0) ∧
        (∀ n, ∀ v ∈ M, ∀ e : ℕ,
          Z (n + e) (F (e : ℤ) v) = fun s => Z n v s ^ (Fintype.card k ^ e)) ∧
        (∀ n : ℕ, ∀ v ∈ M, F (-(n : ℤ)) v ∈ S ↔ ∀ r, evalAt 0 (H r) (Z n v) = 0) ∧
        (∀ n : ℕ, ∀ v ∈ M, ∀ m : ℕ,
          F (-(n : ℤ)) v + F ((m : ℤ) - n) y ∈ S ↔
          ∀ r, evalAt (PowerSeries.X ^ (Fintype.card k ^ m)) (H r) (Z n v) = 0))
    (X : Set V) (hX : X ∈ P) :
    ∃ A : Set V, A.Finite ∧ ∃ T : V → Set V, (∀ a ∈ A, F 1 '' T a = T a) ∧
      X = ⋃ a ∈ A, (a + ·) '' T a := by
  refine theorem_B_reduction_proof F wf hcut hf hexh hK ho ?_ ?_ ?_ X hX
  · intro S hS N
    have hpre : {x | F (N : ℤ) x ∈ M} = F (-(N : ℤ)) '' M := by
      ext x
      constructor
      · intro hx
        exact ⟨F N x, hx, by rw [map_neg, AddAut.neg_apply_self]⟩
      · rintro ⟨v, hv, rfl⟩
        change F N (F (-(N : ℤ)) v) ∈ M
        rwa [map_neg, AddAut.apply_neg_self]
    change IsCompact (S ∩ {x | F (N : ℤ) x ∈ M})
    rw [hpre]
    exact (hK.image (hc _)).inter_left (hclosed S hS)
  · intro S hS N a ha hma
    obtain ⟨d, l, H, Z, hz, hs, he⟩ := hb S hS N a ha hma
    exact sec4_1_bounded_chart_proof F hf N a (hc _) (ho _ hma) H Z hz hs he
  · intro S hS y hy
    obtain ⟨d, l, H, Z, hz, hs, he₀, he⟩ := hu S hS y hy
    exact sec4_2_unbounded_chart_proof F hf y H Z hz hs he₀ he

end OrdinaryML
