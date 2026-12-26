-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Frobenius difference isogeny on the abelian quotient (§7, proof of Lemma 7.1)

The following is the geometric interpretation over an algebraically closed field of
characteristic `p > 0`. Lean takes the maps and polynomial identities as inputs.
It does not identify a supplied endomorphism with a specific geometric Frobenius.
1. Over a finite field `𝔽_q` (`q ≥ 2`) of definition of `C` splitting its maximal torus, the
   Chevalley–Barsotti exact sequence `0 → T₀ → C₀ → Ab₀ → 0` and `q`-power relative Frobenius
   base-change to `0 → T → C → Ab → 0` over `L`, where `φ : C → C` acts as `[q]` on `T` and induces
   the `q`-Frobenius endomorphism `F : Ab → Ab` (`F ∘ α = α ∘ φ`).
2. By Weil's Riemann hypothesis for abelian varieties over `𝔽_q` (`[PR, proof of Thm. 3.6]`,
   `[GM, Fact 3.1]`; Weil 1948; Mumford, *Abelian Varieties*, §§19, 21), `F` is annihilated by a
   monic Weil polynomial `P ∈ ℤ[X]` whose complex roots all have absolute value `√q`.
3. Since `q ≥ 2`, `q ≠ √q`, so `m := P(q) ∈ ℤ` is nonzero (`eval_ne_zero_of_roots_sqrt`).
4. In `ℤ[X]`, `X - q` divides `P(X) - P(q)` (`Polynomial.X_sub_C_dvd_sub_C_eval`). Evaluating at `F`
   in `AddMonoid.End Ab(L)` and defining `ψ := F - [q] : Ab → Ab` via `SemiabelianVariety.addHom`
   and `SemiabelianVariety.zsmulHom` produces an endomorphism `gEnd` of `Ab(L)` satisfying
   `ψ ∘ gEnd = [m] = gEnd ∘ ψ` on `Ab(L)`.
5. Consequently `ker ψ` is killed by the nonzero integer `|m|`, hence finite by finiteness of
   `|m|`-torsion, and `ψ` is surjective on `Ab(L)` by divisibility (`B.divisible`).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Polynomial

namespace OrdinaryML.Honest

/-- If `q ≥ 2` and every complex root of `P ∈ ℤ[X]` has absolute value `√q`, then `P(q) ≠ 0`. -/
theorem eval_ne_zero_of_roots_sqrt {P : ℤ[X]} {q : ℕ} (hq : 2 ≤ q)
    (hroots : ∀ ζ : ℂ, Polynomial.aeval ζ P = 0 → ‖ζ‖ = Real.sqrt (q : ℝ)) :
    P.eval (q : ℤ) ≠ 0 := by
  intro heval
  have hroot : Polynomial.aeval (q : ℂ) P = 0 := by
    have hcast : (q : ℂ) = algebraMap ℤ ℂ (q : ℤ) := by simp
    rw [hcast, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, heval, map_zero]
  have hnorm : ‖(q : ℂ)‖ = Real.sqrt (q : ℝ) := hroots (q : ℂ) hroot
  rw [Complex.norm_natCast] at hnorm
  have hsq : (q : ℝ) ^ 2 = (q : ℝ) := by
    calc (q : ℝ) ^ 2 = (Real.sqrt (q : ℝ)) ^ 2 := by rw [← hnorm]
      _ = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  nlinarith

/-- Geometric and arithmetic inputs for the §7 Frobenius difference isogeny on constant
semiabelian varieties over an algebraically closed field `L` of characteristic `p`:
* `frobenius_model`: descent of a constant semiabelian variety `C/L` to a finite field `𝔽_q`
  (`q ≥ 2`) splitting its maximal torus, base change to `L` of the Chevalley–Barsotti exact
  sequence `0 → T₀ → C₀ → Ab₀ → 0` [Chevalley; Barsotti; Conrad, *J. Ramanujan Math. Soc.* 17
  (2002); SGA 3] and `q`-power Frobenius `φ : C → C` acting by `[q]` on `T` and inducing
  `F : Ab → Ab`, together with the monic Weil polynomial `P ∈ ℤ[X]` of `F` having all complex
  roots of absolute value `√q` and annihilating `F` [Weil, *Variétés abéliennes et courbes
  algébriques* (1948); Mumford, *Abelian Varieties*, §19 and §21 Thm. 4; Milne, *Abelian
  Varieties*, Thm. 19.1; cited in `[PR, proof of Thm. 3.6]` and `[GM, Fact 3.1]`].
* `finite_torsion`: finiteness of geometric `n`-torsion `G(L)[n]` for `n ≠ 0` [Mumford, *Abelian
  Varieties*, §6; Milne, *Abelian Varieties*, Thm. 7.2 / Prop. 8.1; SGA 3, Exp. IX]. -/
structure WeilInputs (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]
    (B : GroupFacts p L) : Prop where
  /-- Properties supplied by a split finite-field model: Chevalley–Barsotti torus-abelian exact sequence, `q`-Frobenius `φ`
  acting by `[q]` on `T` and inducing `F` on `Ab`, and Weil polynomial `P` with all complex roots
  of absolute value `√q` annihilating `F` (`[PR, proof of Thm. 3.6]`). -/
  frobenius_model : ∀ C : SemiabelianVariety L, C.IsConstant p →
    ∃ (φ : SemiabelianVariety.Hom C C) (q : ℕ) (T Ab : SemiabelianVariety L)
      (i : SemiabelianVariety.Hom T C) (α : SemiabelianVariety.Hom C Ab)
      (F : SemiabelianVariety.Hom Ab Ab) (P : ℤ[X]),
      2 ≤ q ∧
      IsClosedImmersion i.hom.hom.left ∧ GroupScheme.IsTorus T.toGroupScheme ∧ Ab.IsAbelian ∧
      Function.Surjective (SemiabelianVariety.mapPoints α) ∧
      ((SemiabelianVariety.mapPoints α).ker : Set (SemiabelianVariety.RationalPoints C)) =
        Set.range (SemiabelianVariety.mapPoints i) ∧
      (∀ H (f : SemiabelianVariety.Hom C H),
        (SemiabelianVariety.mapPoints α).ker ≤ (SemiabelianVariety.mapPoints f).ker →
        ∃ g : SemiabelianVariety.Hom Ab H,
          ∀ x, SemiabelianVariety.mapPoints g (SemiabelianVariety.mapPoints α x) =
            SemiabelianVariety.mapPoints f x) ∧
      (∀ t, SemiabelianVariety.mapPoints φ (SemiabelianVariety.mapPoints i t) =
        (q : ℤ) • SemiabelianVariety.mapPoints i t) ∧
      (∀ x, SemiabelianVariety.mapPoints F (SemiabelianVariety.mapPoints α x) =
        SemiabelianVariety.mapPoints α (SemiabelianVariety.mapPoints φ x)) ∧
      P.Monic ∧
      (∀ ζ : ℂ, Polynomial.aeval ζ P = 0 → ‖ζ‖ = Real.sqrt (q : ℝ)) ∧
      Polynomial.aeval
        (show AddMonoid.End (SemiabelianVariety.RationalPoints Ab) from
          SemiabelianVariety.mapPoints F) P = 0
  /-- Finiteness of geometric `n`-torsion `G(L)[n]` for every nonzero `n : ℕ`. -/
  finite_torsion : ∀ (G : SemiabelianVariety L) (n : ℕ), n ≠ 0 →
    {x : SemiabelianVariety.RationalPoints G | n • x = 0}.Finite

/-- §7 Frobenius difference isogeny (proof of Lemma 7.1): given `WeilInputs` on a constant semiabelian variety `C/L`,
`ψ := F - [q] : Ab ⟶ Ab` satisfies `ψ ∘ α = α ∘ (φ - [q])`, is surjective on `L`-points, and has
finite kernel on `L`-points. -/
theorem WeilInputs.difference {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L]
    [CharP L p] {B : GroupFacts p L} (D : WeilInputs p L B) :
    ∀ C : SemiabelianVariety L, C.IsConstant p →
      ∃ (φ : SemiabelianVariety.Hom C C) (q : ℕ) (T Ab : SemiabelianVariety L)
        (i : SemiabelianVariety.Hom T C) (α : SemiabelianVariety.Hom C Ab)
        (ψ : SemiabelianVariety.Hom Ab Ab),
        IsClosedImmersion i.hom.hom.left ∧ GroupScheme.IsTorus T.toGroupScheme ∧ Ab.IsAbelian ∧
        Function.Surjective (SemiabelianVariety.mapPoints α) ∧
        ((SemiabelianVariety.mapPoints α).ker : Set (SemiabelianVariety.RationalPoints C)) =
          Set.range (SemiabelianVariety.mapPoints i) ∧
        (∀ H (f : SemiabelianVariety.Hom C H),
          (SemiabelianVariety.mapPoints α).ker ≤ (SemiabelianVariety.mapPoints f).ker →
          ∃ g : SemiabelianVariety.Hom Ab H,
            ∀ x, SemiabelianVariety.mapPoints g (SemiabelianVariety.mapPoints α x) =
              SemiabelianVariety.mapPoints f x) ∧
        (∀ t, SemiabelianVariety.mapPoints φ (SemiabelianVariety.mapPoints i t) =
          (q : ℤ) • SemiabelianVariety.mapPoints i t) ∧
        (∀ x, SemiabelianVariety.mapPoints ψ (SemiabelianVariety.mapPoints α x) =
          SemiabelianVariety.mapPoints α (SemiabelianVariety.mapPoints φ x) -
            (q : ℤ) • SemiabelianVariety.mapPoints α x) ∧
        Function.Surjective (SemiabelianVariety.mapPoints ψ) ∧
        (SemiabelianVariety.mapPoints ψ).ker.carrier.Finite := by
  intro C hC
  obtain ⟨φ, q, T, Ab, i, α, F, P, hq, hi, hT, hAb, hα_surj, hα_ker, hα_univ,
    hφi, hFα, -, hP_roots, hPF⟩ := D.frobenius_model C hC
  let ψ : SemiabelianVariety.Hom Ab Ab :=
    SemiabelianVariety.addHom F (SemiabelianVariety.zsmulHom Ab (-(q : ℤ)))
  have hψ_apply : ∀ y : SemiabelianVariety.RationalPoints Ab,
      SemiabelianVariety.mapPoints ψ y =
        SemiabelianVariety.mapPoints F y - (q : ℤ) • y := fun y => by
    rw [SemiabelianVariety.mapPoints_addHom, AddMonoidHom.add_apply,
      SemiabelianVariety.mapPoints_zsmulHom, neg_smul, sub_eq_add_neg]
  let fEnd : AddMonoid.End (SemiabelianVariety.RationalPoints Ab) :=
    SemiabelianVariety.mapPoints F
  let ψEnd : AddMonoid.End (SemiabelianVariety.RationalPoints Ab) :=
    SemiabelianVariety.mapPoints ψ
  have hψEnd : ψEnd = fEnd - ((q : ℤ) : AddMonoid.End (SemiabelianVariety.RationalPoints Ab)) := by
    ext y
    exact hψ_apply y
  let m : ℤ := P.eval (q : ℤ)
  have hm : m ≠ 0 := eval_ne_zero_of_roots_sqrt hq hP_roots
  obtain ⟨Q, hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (q : ℤ)) (p := P)
  let gEnd : AddMonoid.End (SemiabelianVariety.RationalPoints Ab) :=
    -Polynomial.aeval fEnd Q
  have h_eval_lhs : Polynomial.aeval fEnd (P - Polynomial.C m) =
      -((m : ℤ) : AddMonoid.End (SemiabelianVariety.RationalPoints Ab)) := by
    rw [map_sub, hPF, Polynomial.aeval_C, eq_intCast, zero_sub]
  have h_eval_X : Polynomial.aeval fEnd (Polynomial.X - Polynomial.C (q : ℤ)) = ψEnd := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast, hψEnd]
  have h_right : ψEnd * gEnd =
      ((m : ℤ) : AddMonoid.End (SemiabelianVariety.RationalPoints Ab)) := by
    have h1 := congrArg (Polynomial.aeval fEnd) hQ
    rw [h_eval_lhs, map_mul, h_eval_X] at h1
    calc ψEnd * gEnd = -(ψEnd * Polynomial.aeval fEnd Q) := mul_neg _ _
      _ = -(-((m : ℤ) : AddMonoid.End (SemiabelianVariety.RationalPoints Ab))) := by rw [← h1]
      _ = ((m : ℤ) : AddMonoid.End (SemiabelianVariety.RationalPoints Ab)) := neg_neg _
  have h_left : gEnd * ψEnd =
      ((m : ℤ) : AddMonoid.End (SemiabelianVariety.RationalPoints Ab)) := by
    have h1 := congrArg (Polynomial.aeval fEnd) (hQ.trans (mul_comm _ _))
    rw [h_eval_lhs, map_mul, h_eval_X] at h1
    calc gEnd * ψEnd = -(Polynomial.aeval fEnd Q * ψEnd) := neg_mul _ _
      _ = -(-((m : ℤ) : AddMonoid.End (SemiabelianVariety.RationalPoints Ab))) := by rw [← h1]
      _ = ((m : ℤ) : AddMonoid.End (SemiabelianVariety.RationalPoints Ab)) := neg_neg _
  let n : ℕ := m.natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
  refine ⟨φ, q, T, Ab, i, α, ψ, hi, hT, hAb, hα_surj, hα_ker, hα_univ, hφi, ?_, ?_, ?_⟩
  · intro x
    rw [hψ_apply, hFα]
  · intro y
    obtain ⟨w, hw⟩ := B.divisible Ab y n hn
    rcases Int.natAbs_eq m with hm_pos | hm_neg
    · refine ⟨gEnd w, ?_⟩
      change (ψEnd * gEnd) w = y
      rw [h_right, AddMonoid.End.intCast_apply, hm_pos, natCast_zsmul, hw]
    · refine ⟨gEnd (-w), ?_⟩
      change (ψEnd * gEnd) (-w) = y
      rw [h_right, AddMonoid.End.intCast_apply, hm_neg, neg_smul, smul_neg, neg_neg,
        natCast_zsmul, hw]
  · refine (D.finite_torsion Ab n hn).subset ?_
    intro y hy
    have hψy : ψEnd y = 0 := hy
    have hmy : m • y = 0 := by
      calc m • y = (gEnd * ψEnd) y := by rw [h_left, AddMonoid.End.intCast_apply]
        _ = gEnd (ψEnd y) := rfl
        _ = 0 := by rw [hψy, map_zero]
    show n • y = 0
    rcases Int.natAbs_eq m with hm_pos | hm_neg
    · rw [← natCast_zsmul, ← hm_pos]
      exact hmy
    · have hny : -((n : ℤ) • y) = 0 := by
        rw [← neg_smul, ← hm_neg]
        exact hmy
      rw [← natCast_zsmul]
      exact neg_eq_zero.mp hny

end OrdinaryML.Honest
