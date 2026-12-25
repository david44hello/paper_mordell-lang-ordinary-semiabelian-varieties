-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs

/-!
# The product of constant formal models (§6, last paragraph)

"The same conclusion holds for the product with a constant semiabelian scheme over `k`, without
any ordinarity condition on that factor, by taking the product of `(10)` with its given formal
model." Given formal data (`FormalData`) for two factors and an injective homomorphism
`j : Pt₁ × Pt₂ → Pt` (in the application `(a, c) ↦ inl a + inr c` into the product variety),
`FormalData.prod` is formal data for the product: points `FP₁ × FP₂`, `𝒫(R) = 𝒫₁(R) × 𝒫₂(R)`,
Frobenius `F₁ × F₂`, coordinates `(z₁, z₂)` and the product group law, each half in its own
variables. The fields are proved here, not assumed.
-/

@[expose] public section

namespace OrdinaryML

namespace FormalData

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
  [TopologicalSpace k] [DiscreteTopology k] {Pt₁ Pt₂ Pt : Type} [AddCommGroup Pt₁]
  [AddCommGroup Pt₂] [AddCommGroup Pt]

/-- The variables `(Z₁, W₁)` of the first factor's law among the variables `(Z, W)` of the product
law, `Z = (Z₁, Z₂)`, `W = (W₁, W₂)`. -/
def prodVarsL (g₁ g₂ : ℕ) : Fin g₁ ⊕ Fin g₁ → Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) :=
  Sum.map (Fin.castAdd g₂) (Fin.castAdd g₂)

/-- The variables `(Z₂, W₂)` of the second factor's law among the variables of the product law. -/
def prodVarsR (g₁ g₂ : ℕ) : Fin g₂ ⊕ Fin g₂ → Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) :=
  Sum.map (Fin.natAdd g₁) (Fin.natAdd g₁)

/-- The product group law: the first `g₁` components are the first law in the variables
`(Z₁, W₁)`, the last `g₂` the second law in `(Z₂, W₂)`. -/
noncomputable def prodLaw {g₁ g₂ : ℕ} (law₁ : Fin g₁ → MvPowerSeries (Fin g₁ ⊕ Fin g₁) k)
    (law₂ : Fin g₂ → MvPowerSeries (Fin g₂ ⊕ Fin g₂) k) :
    Fin (g₁ + g₂) → MvPowerSeries (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) k :=
  Fin.append
    (fun i => MvPowerSeries.subst (fun v => MvPowerSeries.X (prodVarsL g₁ g₂ v)) (law₁ i))
    (fun i => MvPowerSeries.subst (fun v => MvPowerSeries.X (prodVarsR g₁ g₂ v)) (law₂ i))

omit [Fintype k] [TopologicalSpace k] [DiscreteTopology k] in
theorem appended_zero {m n : ℕ} {x : Fin m → PowerSeries k} {y : Fin n → PowerSeries k}
    (hx : ∀ i, PowerSeries.constantCoeff (x i) = 0)
    (hy : ∀ i, PowerSeries.constantCoeff (y i) = 0) :
    ∀ i, PowerSeries.constantCoeff (Fin.append x y i) = 0 := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, hx]
  · rw [Fin.append_right, hy]

open MvPowerSeries in
omit [Fintype k] [TopologicalSpace k] [DiscreteTopology k] in
theorem subst_block {m n : ℕ}
    (f : Fin m → Fin n) (z w : Fin n → PowerSeries k)
    (hz : ∀ i, PowerSeries.constantCoeff (z i) = 0)
    (hw : ∀ i, PowerSeries.constantCoeff (w i) = 0)
    (law : MvPowerSeries (Fin m ⊕ Fin m) k) :
    subst (Sum.elim z w) (subst (fun v => X (R := k) (Sum.map f f v)) law) =
      subst (Sum.elim (z ∘ f) (w ∘ f)) law := by
  have h : HasSubst (Sum.elim z w) := by
    apply hasSubst_of_constantCoeff_zero
    rintro (i | i)
    · exact hz i
    · exact hw i
  have hs : HasSubst (fun v => X (R := k) (Sum.map f f v)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  rw [subst_comp_subst_apply hs h]
  have he : (fun v => subst (Sum.elim z w) (X (R := k) (Sum.map f f v))) =
      Sum.elim (z ∘ f) (w ∘ f) := by
    funext v
    cases v <;> simp [subst_X h]
  rw [he]

open scoped PowerSeries.WithPiTopology in
/-- §6, last paragraph: the product of two constant formal models is a constant formal model. -/
noncomputable def prod (Φ₁ : FormalData p k Pt₁) (Φ₂ : FormalData p k Pt₂) (j : Pt₁ × Pt₂ →+ Pt)
    (hj : Function.Injective j) : FormalData p k Pt where
  g := Φ₁.g + Φ₂.g
  FP := Φ₁.FP × Φ₂.FP
  emb := j.comp (Φ₁.emb.prodMap Φ₂.emb)
  emb_injective := hj.comp (Prod.map_injective.2 ⟨Φ₁.emb_injective, Φ₂.emb_injective⟩)
  PR := Φ₁.PR.prod Φ₂.PR
  frob := Φ₁.frob.prodCongr Φ₂.frob
  frob_mem := fun x hx => ⟨Φ₁.frob_mem x.1 hx.1, Φ₂.frob_mem x.2 hx.2⟩
  exists_frob_pow_mem := by
    intro x
    obtain ⟨m, hm⟩ := Φ₁.exists_frob_pow_mem x.1
    obtain ⟨n, hn⟩ := Φ₂.exists_frob_pow_mem x.2
    have h₁ : Set.MapsTo Φ₁.frob Φ₁.PR Φ₁.PR := fun _ h => Φ₁.frob_mem _ h
    have h₂ : Set.MapsTo Φ₂.frob Φ₂.PR Φ₂.PR := fun _ h => Φ₂.frob_mem _ h
    refine ⟨m+n, ?_⟩
    change (Prod.map (⇑Φ₁.frob) (⇑Φ₂.frob))^[m+n] x ∈ Φ₁.PR.prod Φ₂.PR
    rw [Prod.map_iterate]
    constructor
    · change (⇑Φ₁.frob)^[m+n] x.1 ∈ Φ₁.PR
      rw [add_comm, Function.iterate_add_apply]
      exact h₁.iterate n hm
    · change (⇑Φ₂.frob)^[m+n] x.2 ∈ Φ₂.PR
      rw [Function.iterate_add_apply]
      exact h₂.iterate m hn
  coord x := Fin.append (Φ₁.coord x.1) (Φ₂.coord x.2)
  constantCoeff_coord := fun x hx =>
    appended_zero (Φ₁.constantCoeff_coord x.1 hx.1) (Φ₂.constantCoeff_coord x.2 hx.2)
  coord_injOn := by
    intro x hx y hy h
    apply Prod.ext
    · apply Φ₁.coord_injOn hx.1 hy.1
      funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd Φ₂.g i)
    · apply Φ₂.coord_injOn hx.2 hy.2
      funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd Φ₁.g i)
  coord_zero := by
    funext i
    refine Fin.addCases (fun t => ?_) (fun t => ?_) i
    · simp [Φ₁.coord_zero]
    · simp [Φ₂.coord_zero]
  law := prodLaw Φ₁.law Φ₂.law
  coord_add := by
    intro x hx y hy
    have hz := appended_zero (Φ₁.constantCoeff_coord _ hx.1) (Φ₂.constantCoeff_coord _ hx.2)
    have hw := appended_zero (Φ₁.constantCoeff_coord _ hy.1) (Φ₂.constantCoeff_coord _ hy.2)
    funext i
    refine Fin.addCases (fun t => ?_) (fun t => ?_) i
    · simp only [prodLaw, Fin.append_left, prodVarsL, Prod.fst_add, Φ₁.coord_add _ hx.1 _ hy.1]
      rw [subst_block (Fin.castAdd Φ₂.g) _ _ hz hw]
      simp only [Function.comp_def, Fin.append_left]
    · simp only [prodLaw, Fin.append_right, prodVarsR, Prod.snd_add, Φ₂.coord_add _ hx.2 _ hy.2]
      rw [subst_block (Fin.natAdd Φ₁.g) _ _ hz hw]
      simp only [Function.comp_def, Fin.append_right]
  coord_frob := by
    intro x hx
    change Fin.append (Φ₁.coord (Φ₁.frob x.1)) (Φ₂.coord (Φ₂.frob x.2)) = _
    rw [Φ₁.coord_frob _ hx.1, Φ₂.coord_frob _ hx.2]
    funext i
    refine Fin.addCases (fun t => ?_) (fun t => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  continuous_coord_smul := by
    intro x hx
    apply continuous_pi
    intro i
    refine Fin.addCases (fun t => ?_) (fun t => ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply t).comp (Φ₁.continuous_coord_smul x.1 hx.1)
    · simp only [Fin.append_right]
      exact (continuous_apply t).comp (Φ₂.continuous_coord_smul x.2 hx.2)

end FormalData

end OrdinaryML
