-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Algebra.Module.Equiv.Basic

namespace OrdinaryML

/-- Division in a contracting lattice. Strip off the unit part of an integer
in the p-adic integers, then cancel its remaining p-power on the ambient group. -/
public theorem sec3_1_division_hull_proof {p : ℕ} [Fact p.Prime] {P : Type*} [AddCommGroup P]
    [Module ℤ_[p] P] (htf : ∀ (m : ℤ) (x : P), m ≠ 0 → m • x = 0 → x = 0)
    (F : P ≃ₗ[ℤ_[p]] P) (M : Submodule ℤ_[p] P)
    (h5 : ∀ a : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x ∈ M, ∃ y ∈ M,
      (F ^ n) x = (p : ℤ_[p]) ^ a • y)
    (hidx : ∀ n : ℕ, ∃ e : ℕ, ∀ x ∈ M, ∃ y ∈ M, (p : ℤ_[p]) ^ e • x = (F ^ n) y) (x : P) :
    (∃ n : ℕ, (F ^ n) x ∈ M) ↔ ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ M := by
  have hp : (p : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨e, he⟩ := hidx n
    obtain ⟨y, hy, hxy⟩ := he _ hn
    refine ⟨(p : ℤ) ^ e, pow_ne_zero _ hp, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_pow, Int.cast_natCast]
    have eq : (p : ℤ_[p]) ^ e • x = y := by
      apply (F ^ n).injective
      rw [map_smul, hxy]
    rwa [eq]
  · rintro ⟨m, hm, hmx⟩
    have hm' : (m : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hm
    let a := (m : ℤ_[p]).valuation
    have hpx : (p : ℤ_[p]) ^ a • x ∈ M := by
      rw [← Int.cast_smul_eq_zsmul ℤ_[p], PadicInt.unitCoeff_spec hm', mul_smul] at hmx
      have h := M.smul_mem (↑(PadicInt.unitCoeff hm')⁻¹ : ℤ_[p]) hmx
      rwa [← mul_smul, Units.inv_mul, one_smul] at h
    obtain ⟨n, hn⟩ := h5 a
    obtain ⟨y, hy, hxy⟩ := hn n le_rfl _ hpx
    rw [map_smul] at hxy
    have heq : (F ^ n) x - y = 0 := by
      apply htf ((p : ℤ) ^ a) _ (pow_ne_zero _ hp)
      rw [← Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_pow, Int.cast_natCast, smul_sub, hxy, sub_self]
    exact ⟨n, (sub_eq_zero.mp heq).symm ▸ hy⟩

end OrdinaryML
