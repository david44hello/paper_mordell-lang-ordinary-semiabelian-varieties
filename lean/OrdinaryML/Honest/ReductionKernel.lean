-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.ModelCompletion

/-! # From a comparison over R to the actual kernel of reduction -/
@[expose] public section
open CategoryTheory AlgebraicGeometry

namespace OrdinaryML.Honest
open SemiabelianVariety

namespace ModelLevels
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
    {B : Type} [CommRing B] {ρ : B →+* PowerSeries k} {M : GroupScheme B}
    {G : SemiabelianVariety (LocalKbar k)} {I : IntegralModel G.RationalPoints}
    {i : GroupScheme.baseChange ((ιR p k 0).comp ρ) M ≅ G.toGroupScheme}
    {d : ℕ} {Φ : FormalGroupLaw k (Fin d)} {Ψ : FormalGroupLaw (PowerSeries k) (Fin d)}
    (L : ModelLevels p ρ M (G := G) i I) (P : ModelParameters ρ M Φ Ψ) (c : IntegralChange Φ Ψ)

/-- Compose the change of parameters, the smooth chart and generic
restriction at one level. -/
noncomputable def point (n : ℕ) (x : FormalPointsR Φ) : I.formal :=
  ⟨(L.incl n (P.sectionAt n (c.eval n x))).val, (I.formal_iff _).mpr
    ((L.closed n _).mpr ((P.range n _).mp ⟨_, rfl⟩))⟩

noncomputable def atLevel (n : ℕ) : FormalPointsR Φ →+ I.formal :=
  AddMonoidHom.mk' (L.point P c n) (by
    intro x y
    apply Subtype.ext
    change (L.incl n (P.sectionAt n (c.eval n (x + y)))).val =
      (L.incl n (P.sectionAt n (c.eval n x))).val + (L.incl n (P.sectionAt n (c.eval n y))).val
    rw [P.sum n (c.eval n x) (c.eval n y) _ (c.hom n x y), map_add]
    rfl)

theorem injective (n : ℕ) : Function.Injective (L.atLevel P c n) := by
  intro x y h
  apply (c.eval n).injective
  apply P.unique n
  apply L.separated n
  exact Subtype.ext (congrArg (fun z : I.formal => z.val) h)

theorem covers (z : I.formal) : ∃ n x, L.atLevel P c n x = z := by
  obtain ⟨y, hy, he⟩ := z.property
  have hz : I.red y = 0 := hy
  obtain ⟨n, s, rfl⟩ := L.union y
  obtain ⟨u, rfl⟩ := (P.range n s).mpr ((L.closed n s).mp hz)
  obtain ⟨x, rfl⟩ := (c.eval n).surjective u
  exact ⟨n, x, Subtype.ext he⟩

omit [CharP k p] [Fact p.Prime] in
private theorem pullback_eq {E : Type} [Field E] (e f : PowerSeries k →+* E)
    (h : ∀ x, f (PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero x) = e x) :
    Spec.map (CommRingCat.ofHom f) ≫
      Spec.map (CommRingCat.ofHom ((PowerSeries.expand (Fintype.card k)
        Fintype.card_ne_zero).toRingHom : PowerSeries k →+* PowerSeries k)) =
    Spec.map (CommRingCat.ofHom e) := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact h x

theorem step (n : ℕ) (x : FormalPointsR Φ) :
    L.atLevel P c (n + 1) (FormalPointsR.frobR Φ x) = L.atLevel P c n x := by
  apply Subtype.ext
  apply modelPoint_injective (A := G) i
  change modelPoint (A := G) i (L.incl (n + 1)
      (P.sectionAt (n + 1) (c.eval (n + 1) (FormalPointsR.frobR Φ x)))).val =
    modelPoint (A := G) i (L.incl n (P.sectionAt n (c.eval n x))).val
  rw [L.generic, L.generic, c.natural, P.natural]
  erw [← Category.assoc, pullback_eq _ _ (ιR_succ_expand p k n)]

/-- Actual reduction kernel over the perfect valuation ring. -/
noncomputable def identify : FormalPointsInf Φ ≃+ I.formal :=
  FormalPointsInf.identify (L.atLevel P c) (L.step P c) (L.injective P c) (L.covers P c)

end ModelLevels
end OrdinaryML.Honest
