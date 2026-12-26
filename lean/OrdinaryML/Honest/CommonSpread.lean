-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.FunctionRing

/-!
# Simultaneous spreading in Proposition 6.1

Start with models and germs on individual principal opens. Intersect
all the opens and the smooth locus *before* taking the closed point.
Both models and every section then pull back to the same chart.
-/
@[expose] public section
namespace OrdinaryML.Honest
namespace FunctionRing

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] {K : Subfield L}
    {D : Type} [Fintype D] {A C : SemiabelianVariety L}
    {x : D → A.RationalPoints} {y : D → C.RationalPoints}
    (U : FunctionRing p K) (W : SmoothLocus U)
    {U₁ U₂ : FunctionRing p K} (O : FactorSpread U₁.j A x) (T : FactorSpread U₂.j C y)
    (f : U₁.B →+* U.B) (g : U₂.B →+* U.B)

/-- A closed point in the intersection has finite residue field even if
the original function field has positive transcendence degree. -/
theorem goodPoint (hf : Function.Injective f) (hg : Function.Injective g) : ∃ m : Ideal U.B, m.IsMaximal ∧ Finite (U.B ⧸ m) ∧ W.a ∉ m ∧
    f O.denominator * g T.denominator ∉ m := by
  obtain ⟨m, hm, hn, hf⟩ := U.closedPoint _
    (mul_ne_zero W.nonzero (mul_ne_zero
      ((map_ne_zero_iff f hf).mpr O.nonzero) ((map_ne_zero_iff g hg).mpr T.nonzero)))
  exact ⟨m, hm, hf, fun h => hn (m.mul_mem_right _ h), fun h => hn (m.mul_mem_left _ h)⟩

/-- The common chart receives the whole affine ring of each factor.
It inverts all the indicated denominators. The fraction maps agree on K. -/
structure Placement (S : FunctionRing p K) (P : Spread p K) (b : S.B) where
  map : S.B →+* P.patch.A
  inj : Function.Injective map
  unit : IsUnit (map b)
  frac : FractionRing S.B →+* FractionRing P.patch.A
  ring : ∀ z, frac (algebraMap S.B (FractionRing S.B) z) =
    algebraMap P.patch.A (FractionRing P.patch.A) (map z)
  field : ∀ z, frac (S.base z) = P.base z

noncomputable def fractions {R A : Type} [CommRing R] [CommRing A] [IsDomain R] [IsDomain A]
    (f : R →+* A) (hf : Function.Injective f) : FractionRing R →+* FractionRing A :=
  IsFractionRing.lift (g := (algebraMap A (FractionRing A)).comp f)
    ((IsFractionRing.injective _ _).comp hf)

theorem fractions_eq {R A : Type} [CommRing R] [CommRing A] [IsDomain R] [IsDomain A]
    (f : R →+* A) (hf : Function.Injective f) (z : R) :
    fractions f hf (algebraMap R (FractionRing R) z) = algebraMap A (FractionRing A) (f z) :=
  IsFractionRing.lift_algebraMap _ _

theorem base_eq (hf : Function.Injective f) (he : ∀ z, U.j (f z) = U₁.j z) (z : K) :
    fractions f hf (U₁.base z) = U.base z := by
  have hu : (IsFractionRing.lift U.inj : FractionRing U.B →+* L).comp (fractions f hf) =
      IsFractionRing.lift U₁.inj := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors U₁.B)
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, fractions_eq, IsFractionRing.lift_algebraMap, he]
  apply (IsFractionRing.lift U.inj : FractionRing U.B →+* L).injective
  rw [← RingHom.comp_apply, hu, U₁.compatible, U.compatible]

noncomputable def onChart {m b} (V : Neighborhood U m b) : Spread p K :=
  { k := V.k
    patch := V.patch
    base := (fractions V.map V.inj).comp U.base }

noncomputable def place {m b} (V : Neighborhood U m b) (hf : Function.Injective f)
    (he : ∀ z, U.j (f z) = U₁.j z) (d : U₁.B) (hd : f d ∣ b) :
    Placement U₁ (U.onChart V) d where
  map := V.map.comp f
  inj := V.inj.comp hf
  unit := isUnit_of_dvd_unit (map_dvd V.map hd) V.invert
  frac := (fractions V.map V.inj).comp (fractions f hf)
  ring z := by
    change fractions V.map V.inj (fractions f hf (algebraMap _ _ z)) =
      algebraMap V.patch.A (FractionRing V.patch.A) (V.map (f z))
    rw [fractions_eq, fractions_eq]
  field z := congrArg (fractions V.map V.inj) (U.base_eq f hf he z)

structure Joint {D : Type} [Fintype D] {A C : SemiabelianVariety L}
    {x : D → A.RationalPoints} {y : D → C.RationalPoints} {U₁ U₂ : FunctionRing p K}
    (O : FactorSpread U₁.j A x) (T : FactorSpread U₂.j C y) where
  spread : Spread p K
  first : Placement U₁ spread O.denominator
  second : Placement U₂ spread T.denominator
  /-- Both coefficient rings enter through one subring of L. This keeps
  the two extensions compatible even on common coefficients outside K. -/
  common : ∃ (B : FunctionRing p K) (j : B.B →+* spread.patch.A)
    (f : U₁.B →+* B.B) (g : U₂.B →+* B.B), Function.Injective j ∧
      (∀ z, B.j (f z) = U₁.j z) ∧ (∀ z, B.j (g z) = U₂.j z) ∧
      first.map = j.comp f ∧ second.map = j.comp g

noncomputable def simultaneous (hf : Function.Injective f) (hg : Function.Injective g)
    (he : ∀ z, U.j (f z) = U₁.j z) (he' : ∀ z, U.j (g z) = U₂.j z) : Joint O T :=
  let h := U.goodPoint W O T f g hf hg
  let m := h.choose
  let V := Classical.choice (W.etale m h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2.1
    _ h.choose_spec.2.2.2)
  ⟨U.onChart V, U.place f V hf he _ (dvd_mul_right _ _),
    U.place g V hg he' _ (dvd_mul_left _ _), U, V.map, f, g, V.inj, he, he', rfl, rfl⟩

section Coefficients
variable (p) [CharP L p] {s t : Finset L} (h : SubfieldFG K)

noncomputable def subringMap {R : Type} [CommRing R] [Algebra R L]
    {S T : Subalgebra R L} (hst : S ≤ T) :
    {f : S →+* T // Function.Injective f ∧ ∀ z : S, (f z : L) = z.val} :=
  ⟨(Subalgebra.inclusion hst).toRingHom, Subalgebra.inclusion_injective hst, fun _ => rfl⟩

noncomputable def enlarge (a : s ⊆ t) :
    {f : (adjoin p h s).B →+* (adjoin p h t).B //
      Function.Injective f ∧ ∀ z, (adjoin p h t).j (f z) = (adjoin p h s).j z} := by
  classical
  letI := zmodAlg p L
  exact subringMap (Algebra.adjoin_mono (R := ZMod p)
    (Finset.coe_subset.mpr (Finset.union_subset_union (Finset.Subset.refl h.choose) a)))

open scoped Classical in
noncomputable def assemble (s t : Finset L)
    (O : FactorSpread (adjoin p h s).j A x) (T : FactorSpread (adjoin p h t).j C y)
    (V : SmoothLocus (adjoin p h (s ∪ t))) : Joint O T :=
  let f := enlarge p h (show s ⊆ s ∪ t from Finset.subset_union_left)
  let g := enlarge p h (show t ⊆ s ∪ t from Finset.subset_union_right)
  (adjoin p h (s ∪ t)).simultaneous V O T f.val g.val f.property.1 g.property.1
    f.property.2 g.property.2

end Coefficients
end FunctionRing
end OrdinaryML.Honest
