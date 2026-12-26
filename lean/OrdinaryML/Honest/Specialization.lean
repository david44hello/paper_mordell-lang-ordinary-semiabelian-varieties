-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # Lifting a prescribed closed point to a generic arc (§6) -/

@[expose] public section
namespace OrdinaryML.Honest

open PowerSeries

/-- Affine étale coordinates at a rational point of an integral base.
Only formal smoothness and algebraicity over the coordinate variables are used. -/
structure SmoothChart (k : Type) [Field k] where
  d : ℕ
  A : Type
  [ring : CommRing A]
  [domain : IsDomain A]
  [alg : Algebra (MvPolynomial (Fin d) k) A]
  [smooth : Algebra.FormallySmooth (MvPolynomial (Fin d) k) A]
  [algebraic : Algebra.IsAlgebraic (MvPolynomial (Fin d) k) A]
  point : A →+* k
  a : Fin d → k
  coordinates : ∀ r, point (algebraMap (MvPolynomial (Fin d) k) A r) = MvPolynomial.eval a r

attribute [instance] SmoothChart.ring SmoothChart.domain SmoothChart.alg
  SmoothChart.smooth SmoothChart.algebraic

variable {k : Type} [Field k]

/-- The relation with a nonzero coefficient of degree zero prevents any
nonzero element of the étale algebra from vanishing on the generic arc. -/
theorem injective_over_coordinates {R A S : Type} [CommRing R] [CommRing A] [IsDomain A]
    [CommRing S] [Algebra R A] [Algebra R S] [Algebra.IsAlgebraic R A]
    (h : Function.Injective (algebraMap R S)) (f : A →ₐ[R] S) : Function.Injective f := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  by_contra hn
  obtain ⟨r, hr, y, hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  apply hr
  apply h
  simpa only [map_mul, hx, zero_mul, AlgHom.commutes, map_zero] using congrArg f hy

theorem SmoothChart.lift (U : SmoothChart k) (b : Fin U.d → PowerSeries k)
    (hb : ∀ i, constantCoeff (b i) = U.a i) (hi : AlgebraicIndependent k b) :
    ∃ g : U.A →+* PowerSeries k, Function.Injective g ∧
      ∀ x, constantCoeff (g x) = U.point x := by
  let R := MvPolynomial (Fin U.d) k
  let e : R →+* PowerSeries k := (MvPolynomial.aeval b).toRingHom
  have hres : constantCoeff.comp e = MvPolynomial.eval U.a := by
    ext x <;> simp [e, hb, algebraMap_eq]
  let _ : Algebra R (PowerSeries k) := e.toAlgebra
  let I := Ideal.span ({X} : Set (PowerSeries k))
  let f : U.A →ₐ[R] (PowerSeries k ⧸ I) :=
    { ((Ideal.Quotient.mk I).comp (C.comp U.point)) with
      commutes' := by
        intro r
        change Ideal.Quotient.mk I (C (U.point (algebraMap R U.A r))) = Ideal.Quotient.mk I (e r)
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff, map_sub, constantCoeff_C,
          sub_eq_zero, U.coordinates]
        exact (DFunLike.congr_fun hres r).symm }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  have he : Function.Injective (algebraMap R (PowerSeries k)) :=
    algebraicIndependent_iff_injective_aeval.mp hi
  refine ⟨g.toRingHom, injective_over_coordinates he g, fun x => ?_⟩
  have hx : Ideal.Quotient.mk I (g x) = Ideal.Quotient.mk I (C (U.point x)) :=
    DFunLike.congr_fun hg x
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff, map_sub, constantCoeff_C,
    sub_eq_zero] at hx
  exact hx

/-- A generic arc gives an embedding of the function field. -/
noncomputable def SmoothChart.onFractions (U : SmoothChart k) {g : U.A →+* PowerSeries k}
    (hi : Function.Injective g) : FractionRing U.A →+* LaurentSeries k :=
  IsFractionRing.lift (g := (algebraMap (PowerSeries k) (LaurentSeries k)).comp g)
    ((IsFractionRing.injective (PowerSeries k) (LaurentSeries k)).comp hi)

variable (p : ℕ) [Fact p.Prime] [Fintype k] [CharP k p]

theorem mem_KInf_of_qpow {z : LocalKbar k} (hz : z ^ Fintype.card k ∈ KInf p k) :
    z ∈ KInf p k := by
  obtain ⟨n, a, ha⟩ := hz
  refine ⟨n + 1, a, (frobQ p k).injective ?_⟩
  rw [frobQ_apply, frobQ_apply, ← map_pow, ιK_succ_pow]
  exact ha

theorem mem_KInf_of_ppow {z : LocalKbar k} (n : ℕ) (hz : z ^ p ^ n ∈ KInf p k) :
    z ∈ KInf p k := by
  have hdiv : p ∣ Fintype.card k := by
    have hne : cardExp p k ≠ 0 := by
      intro he
      have h := card_eq_pow_cardExp p k
      rw [he, pow_zero] at h
      exact (ne_of_gt Fintype.one_lt_card) h
    rw [card_eq_pow_cardExp p k]
    exact dvd_pow_self p hne
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    apply ih
    apply mem_KInf_of_qpow p
    obtain ⟨m, hm⟩ := hdiv
    rw [hm, pow_mul]
    rw [pow_succ, pow_mul] at hz
    exact (KInf p k).pow_mem hz m

/-- Extend a function field embedding to the perfect closure. The range
lies in the union of finite levels, without completing that union. -/
theorem extend_perfect {L : Type} [Field L] [CharP L p] (K : Subfield L)
    (j : K →+* LaurentSeries k) :
    ∃ e : perfSub K →+* LocalKbar k,
      (∀ a : K, e (algebraMap K (perfectClosure K L) a) = ιK p k 0 (j a)) ∧
      ∀ x, e x ∈ KInf p k := by
  let _ : Algebra K (LocalKbar k) := ((ιK p k 0).comp j).toAlgebra
  let f := IsAlgClosed.lift (M := LocalKbar k) (R := K) (S := perfectClosure K L)
  refine ⟨f.toRingHom, fun a => f.commutes a, ?_⟩
  change ∀ x : perfectClosure K L, f x ∈ KInf p k
  intro x
  obtain ⟨n, a, ha⟩ := (mem_perfectClosure_iff_pow_mem p).mp
    (show x.val ∈ perfectClosure K L from x.2)
  have he : algebraMap K (perfectClosure K L) a = (x : perfectClosure K L) ^ p ^ n :=
    Subtype.ext ha
  apply mem_KInf_of_ppow p n
  rw [← map_pow, ← he, f.commutes]
  exact ⟨0, j a, rfl⟩

end OrdinaryML.Honest
