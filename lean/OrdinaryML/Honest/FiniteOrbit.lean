-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Proofs.AlgebraicTuple
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Finite orbits in an arbitrary algebraically closed overfield

A transcendental element belongs to a transcendence basis. Translations
of that basis by constants algebraic over the base field extend to the
algebraic closure. This gives infinitely many conjugates even if the
base field is finite.
-/
open Set MvPolynomial
namespace OrdinaryML.Honest

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]

private noncomputable def shift {E : Type} [Field E] (ι : Type) (c : E) :
    MvPolynomial ι E ≃ₐ[E] MvPolynomial ι E :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C c) (aeval fun i => X i - C c)
    (by ext i; simp) (by ext i; simp)

private theorem translate_basis {ι : Type} {v : ι → L} (hv : IsTranscendenceBasis K v)
    (i : ι) (c : K) : ∃ σ : L ≃ₐ[K] L, σ (v i) = v i + algebraMap K L c := by
  let R := Algebra.adjoin K (range v)
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let e : MvPolynomial ι K ≃ₐ[K] R := hv.1.aevalEquiv
  let a : R ≃ₐ[K] R := (e.symm.trans (shift ι c)).trans e
  let σ : L ≃ₐ[K] L :=
    { IsAlgClosure.equivOfEquiv L L a.toRingEquiv with
      commutes' := by
        intro r
        rw [IsScalarTower.algebraMap_apply K R L]
        exact (IsAlgClosure.equivOfEquiv_algebraMap L L a.toRingEquiv _).trans
          (congrArg (algebraMap R L) (a.commutes r)) }
  have ha : a (e (X i)) = e (X i + C c) := by
    simp only [a, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    change e (aeval (fun j => X j + C c) (X i)) = _
    rw [aeval_X]
  have he : algebraMap R L (e (X i)) = v i := by
    rw [show algebraMap R L (e (X i)) = aeval v (X i : MvPolynomial ι K) from
      hv.1.algebraMap_aevalEquiv _, aeval_X]
  have hh : σ (algebraMap R L (e (X i))) = algebraMap R L (a (e (X i))) :=
    IsAlgClosure.equivOfEquiv_algebraMap L L a.toRingEquiv _
  rw [ha, he] at hh
  refine ⟨σ, hh.trans ?_⟩
  exact (hv.1.algebraMap_aevalEquiv (X i + C c)).trans (by simp)

public theorem algebraic_of_finite_orbit (x : L)
    (hf : (Set.range fun σ : L ≃ₐ[K] L => σ x).Finite) : IsAlgebraic K x := by
  by_contra ht
  have hi : AlgebraicIndepOn K id ({x} : Set L) :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set L))).mpr ht
  obtain ⟨s, hs, hv⟩ := exists_isTranscendenceBasis_superset hi
  let i : s := ⟨x, hs (Set.mem_singleton x)⟩
  let E := algebraicClosure K L
  let _ : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have hv' := (Algebra.IsAlgebraic.isTranscendenceBasis_iff K E).mp hv
  have hsub : Set.range (fun c : E => x + algebraMap E L c) ⊆
      Set.range (fun σ : L ≃ₐ[K] L => σ x) := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨σ, hσ⟩ := translate_basis hv' i c
    exact ⟨σ.restrictScalars K, hσ⟩
  have hinj : Function.Injective (fun c : E => x + algebraMap E L c) :=
    fun _ _ h => (algebraMap E L).injective (add_left_cancel h)
  exact (Set.infinite_range_of_injective hinj) (hf.subset hsub)

/-- A coordinate fixed over a perfect subfield belongs to that subfield. -/
public theorem fixed_in_base [PerfectField K] (x : L) (h : ∀ σ : L ≃ₐ[K] L, σ x = x) :
    x ∈ Set.range (algebraMap K L) := by
  have hx := algebraic_of_finite_orbit (K := K) x ((Set.finite_singleton x).subset (by
    rintro _ ⟨σ, rfl⟩; exact h σ))
  let v : Unit → L := fun _ => x
  have hb := OrdinaryML.tuple_degree_le_orbit (K := K) v (fun _ => hx)
  have hsub : Set.range (fun σ : L ≃ₐ[K] L => fun i => σ (v i)) ⊆ {v} := by
    rintro _ ⟨σ, rfl⟩
    exact funext fun _ => h σ
  have hle := hb.trans (Set.encard_mono hsub)
  rw [Set.encard_singleton] at hle
  let _ : Finite (Set.range v) := (Set.finite_range _).to_subtype
  let _ : FiniteDimensional K (IntermediateField.adjoin K (Set.range v)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hx.isIntegral)
  have hn : Module.finrank K (IntermediateField.adjoin K (Set.range v)) ≤ 1 := by exact_mod_cast hle
  have he := le_antisymm hn (Module.finrank_pos (R := K) (M := IntermediateField.adjoin K (Set.range v)))
  exact IntermediateField.mem_bot.mp
    ((IntermediateField.finrank_adjoin_eq_one_iff.mp he) (Set.mem_range_self (f := v) ()))

end OrdinaryML.Honest
