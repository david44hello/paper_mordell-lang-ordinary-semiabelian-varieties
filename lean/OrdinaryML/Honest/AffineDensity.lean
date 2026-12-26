-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Extending a dense set of points using affine charts -/

@[expose] public section
open Set CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace OrdinaryML.Honest
open SemiabelianVariety

variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    {A : Type} [CommRing A] [Algebra E A]

private theorem tensor_detect {I : Type} (v : I → A →ₐ[E] E)
    (w : I → (Ω ⊗[E] A) →ₐ[Ω] Ω)
    (hw : ∀ t (c : Ω) (a : A), w t (c ⊗ₜ[E] a) = v t a • c)
    (hv : ∀ a, (∀ t, v t a = 0) → a = 0)
    (f : Ω ⊗[E] A) (hf : ∀ t, w t f = 0) : f = 0 := by
  classical
  let B := Module.Basis.ofVectorSpace E Ω
  let π (b : Module.Basis.ofVectorSpaceIndex E Ω) : (Ω ⊗[E] A) →ₗ[E] A :=
    (TensorProduct.lid E A).toLinearMap.comp (TensorProduct.map (B.coord b) LinearMap.id)
  have pure (b) (c : Ω) (a : A) : π b (c ⊗ₜ[E] a) = (B.repr c b) • a := by
    simp only [π, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul]
    rfl
  have hsep (b) (x : Ω ⊗[E] A) (t : I) : v t (π b x) = B.coord b (w t x) := by
    induction x using TensorProduct.inductionOn with
    | tmul c a =>
      rw [pure, hw, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hzero (b) : π b f = 0 := hv _ (fun t => by rw [hsep, hf, map_zero])
  have expands (x : Ω ⊗[E] A) :
      ∃ s : Finset (Module.Basis.ofVectorSpaceIndex E Ω),
        (∀ b ∉ s, π b x = 0) ∧ x = ∑ b ∈ s, B b ⊗ₜ[E] (π b x) := by
    induction x using TensorProduct.inductionOn with
    | tmul c a =>
      refine ⟨(B.repr c).support, fun b hb => ?_, ?_⟩
      · rw [pure, Finsupp.notMem_support_iff.mp hb, zero_smul]
      · have hc := B.linearCombination_repr c
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
        conv_lhs => rw [← hc]
        rw [TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun b _ => by rw [pure, TensorProduct.smul_tmul]
    | add x y hx hy =>
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨u, hu, hyu⟩ := hy
      refine ⟨s ∪ u, fun b hb => ?_, ?_⟩
      · rw [Finset.mem_union, not_or] at hb
        rw [map_add, hs b hb.1, hu b hb.2, add_zero]
      · have ex : x = ∑ b ∈ s ∪ u, B b ⊗ₜ[E] π b x :=
          hxs.trans (Finset.sum_subset Finset.subset_union_left fun b _ hb => by simp [hs b hb])
        have ey : y = ∑ b ∈ s ∪ u, B b ⊗ₜ[E] π b y :=
          hyu.trans (Finset.sum_subset Finset.subset_union_right fun b _ hb => by simp [hu b hb])
        conv_lhs => rw [ex, ey, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by rw [map_add, TensorProduct.tmul_add]
  obtain ⟨s, _, he⟩ := expands f
  exact he.trans (by simp [hzero])

variable {P D : Type} [TopologicalSpace P] {G : SemiabelianVariety Ω}

/-- An affine open of X over the common field E. A nonzero regular
function has a nonempty principal open on the original reduced variety.
The comparison on rational points is the tensor evaluation formula. -/
structure AffineComparison (E : Type) [Field E] [Algebra E Ω]
    (i : D → P) (j : D → G.RationalPoints) (X : Set P) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra E A]
  patch : Set D
  value : patch → A →ₐ[E] E
  principal : ∀ a : A, a ≠ 0 → ∃ U : Set P, IsOpen U ∧ (X ∩ U).Nonempty ∧
    ∀ t : D, i t ∈ X ∩ U → ∃ ht : t ∈ patch, value ⟨t, ht⟩ a ≠ 0
  chart : Spec (.of (Ω ⊗[E] A)) ⟶ G.toGroupScheme.X.left
  extended : patch → (Ω ⊗[E] A) →ₐ[Ω] Ω
  evaluates : ∀ t (c : Ω) (a : A), extended t (c ⊗ₜ[E] a) = value t a • c
  points : ∀ t : patch, pointToScheme (j t.val) =
    chart (PrimeSpectrum.comap (extended t).toRingHom (IsLocalRing.closedPoint Ω))

attribute [instance] AffineComparison.ring AffineComparison.algebra

variable {i : D → P} {j : D → G.RationalPoints} {X : Set P} {T : Set D}

theorem AffineComparison.density (C : AffineComparison E i j X)
    (hsub : i '' T ⊆ X) (hd : X ⊆ closure (i '' T)) (y : G.RationalPoints)
    (hy : pointToScheme y ∈ range C.chart) : y ∈ closure (j '' T) := by
  let R := {t : C.patch // t.val ∈ T}
  have detect (a : C.A) (h : ∀ t : R, C.value t.val a = 0) : a = 0 := by
    by_contra hn
    obtain ⟨U, hu, ⟨x, hx, hxu⟩, hc⟩ := C.principal a hn
    obtain ⟨_, hU, t, ht, rfl⟩ := (mem_closure_iff.mp (hd hx)) U hu hxu
    obtain ⟨ht', he⟩ := hc t ⟨hsub (mem_image_of_mem _ ht), hU⟩
    exact he (h ⟨⟨t, ht'⟩, ht⟩)
  have hY : IsClosed (closure (j '' T)) := isClosed_closure
  rw [isClosed_induced_iff] at hY
  obtain ⟨Y, hY, eq⟩ := hY
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal
    (C.chart ⁻¹' Y)).mp (hY.preimage C.chart.continuous)
  have allzero (f : Ω ⊗[E] C.A) (hf : f ∈ I) : f = 0 := by
    refine tensor_detect (fun t : R => C.value t.val) (fun t : R => C.extended t.val)
      (fun t => C.evaluates t.val) detect f ?_
    intro t
    have hp : j t.val.val ∈ closure (j '' T) := subset_closure (mem_image_of_mem j t.property)
    rw [← eq, mem_preimage, C.points] at hp
    have he := (Set.ext_iff.mp hI (PrimeSpectrum.comap (C.extended t.val).toRingHom
      (IsLocalRing.closedPoint Ω))).mp hp
    rw [PrimeSpectrum.mem_zeroLocus] at he
    have hz := he hf
    have hb : (IsLocalRing.closedPoint Ω).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint _).isPrime.ne_top
    rw [PrimeSpectrum.comap_asIdeal, SetLike.mem_coe, Ideal.mem_comap, hb, Ideal.mem_bot] at hz
    exact hz
  obtain ⟨z, hz⟩ := hy
  rw [← eq, mem_preimage, ← hz]
  refine (Set.ext_iff.mp hI z).mpr ?_
  intro f hf
  rw [allzero f hf]
  exact Ideal.zero_mem _

/-- Cover by base changed affine charts. -/
def HasAffineCover (E : Type) [Field E] [Algebra E Ω]
    (i : D → P) (j : D → G.RationalPoints) (X : Set P) (Z : Set G.RationalPoints) : Prop :=
  ∀ y ∈ Z, ∃ R : AffineComparison E i j X, pointToScheme y ∈ Set.range R.chart

theorem HasAffineCover.transfer {Z : Set G.RationalPoints} (h : HasAffineCover E i j X Z)
    (ht : i '' T ⊆ X) (hd : X ⊆ closure (i '' T)) : Z ⊆ closure (j '' T) := by
  intro y hy
  obtain ⟨R, hr⟩ := h y hy
  exact R.density ht hd y hr

end OrdinaryML.Honest
