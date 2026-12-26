-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.ConstantDescent
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Radicial Frobenius Factorization (§5, Lemma 5.1)

The relative Frobenius terminology below describes the intended maps. The formal
inputs are their pointwise and augmentation-ideal properties in `RadicialInputs`.
The proof formalizes the radicial step in the proof of Lemma 5.1: if `u : C ⟶ U` is a homomorphism of
semiabelian varieties over an algebraically closed field `L` of characteristic `p > 0` with `C`
constant (`C.IsConstant p`) and `u` bijective on `L`-points, then a sufficiently high iterated
relative Frobenius `F : C ⟶ C'` onto a constant Frobenius twist `C'` kills the finite local
scheme-theoretic kernel of `u` and therefore factors through `u` via a homomorphism v.
The composite of u followed by v takes constant closed subsets to constant closed subsets.

Specifically, we define on Mathlib's scheme and group-scheme types:
* `SemiabelianVariety.kerObj f`, `SemiabelianVariety.kerHom f`: the generic scheme-theoretic
  kernel `G ×_{f, H, e_H} Spec L` in `Over (Spec (.of L))` of an arbitrary homomorphism `f : G ⟶ H`,
  together with its identity section `SemiabelianVariety.kerId f`.
* `SemiabelianVariety.KerLe f g` and `SemiabelianVariety.kerLe_iff`: generic scheme-theoretic
  kernel containment `ker(f) ⊆ ker(g)` and its equivalence with triviality of the restriction of `g`
  to `ker(f)`.
* `SemiabelianVariety.idSection`, `SemiabelianVariety.idPt`, `SemiabelianVariety.idStalk`,
  `SemiabelianVariety.idAug`, `SemiabelianVariety.augIdeal`, `SemiabelianVariety.idStalkMap`, and
  `SemiabelianVariety.augIdeal_eq_maximalIdeal`: the identity stalk `𝒪_{G, e_G}` and augmentation
  ideal `𝔪_{G, e_G} = ker(ε_G : 𝒪_{G, e_G} → L)`.
* Nilpotence of the maximal / augmentation ideal of any finite local `L`-algebra `A`, yielding a
  uniform Frobenius power `p^n` annihilating every augmentation element and hence annihilating the
  pullback of `augIdeal C'` under `n`-fold relative Frobenius via `SpecToEquivOfLocalRing`.
* `RadicialInputs` and `RadicialInputs.factors`, deriving the radicial factorization and closed
  constant image property (via `B.isClosedMap_of_finite_ker` and `M.image`)
  from three scheme-theoretic inputs specified below.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
open Topology

namespace OrdinaryML.Honest

namespace SemiabelianVariety

section SchemeKernel

variable {L : Type} [Field L]

/-- The identity section `e_G : Spec L ⟶ G` as a scheme morphism. -/
noncomputable def idSection (G : SemiabelianVariety L) :
    Spec (.of L) ⟶ G.toGroupScheme.X.left :=
  η[G.toGroupScheme.X].left

lemma idSection_comp_hom (G : SemiabelianVariety L) :
    idSection G ≫ G.toGroupScheme.X.hom = 𝟙 (Spec (.of L)) :=
  η[G.toGroupScheme.X].w

/-- The underlying topological point of the identity section `e_G : Spec L ⟶ G`. -/
noncomputable def idPt (G : SemiabelianVariety L) : G.toGroupScheme.X.left :=
  idSection G (IsLocalRing.closedPoint L)

lemma map_idPt {G H : SemiabelianVariety L} (f : Hom G H) :
    f.hom.hom.left (idPt G) = idPt H := by
  have h : η[G.toGroupScheme.X] ≫ f.hom.hom = η[H.toGroupScheme.X] := IsMonHom.one_hom f.hom.hom
  exact congrArg (fun m : 𝟙_ (Over (Spec (.of L))) ⟶ H.toGroupScheme.X =>
    (m.left : Spec (.of L) ⟶ H.toGroupScheme.X.left) (IsLocalRing.closedPoint L)) h

/-- The local coordinate stalk `𝒪_{G, e_G}` at the identity point of `G`. -/
noncomputable abbrev idStalk (G : SemiabelianVariety L) : CommRingCat :=
  G.toGroupScheme.X.left.presheaf.stalk (idPt G)

/-- The augmentation map `ε_G : 𝒪_{G, e_G} ⟶ L` induced by the identity section `η[G]`. -/
noncomputable def idAug (G : SemiabelianVariety L) : idStalk G ⟶ .of L :=
  Scheme.stalkClosedPointTo (R := .of L) (idSection G)

/-- The augmentation ideal `ker(ε_G : 𝒪_{G, e_G} → L)` at the identity of `G`. -/
noncomputable def augIdeal (G : SemiabelianVariety L) : Ideal (idStalk G) :=
  RingHom.ker (idAug G).hom

/-- The augmentation ideal of `𝒪_{G, e_G}` coincides with its unique maximal ideal. -/
theorem augIdeal_eq_maximalIdeal (G : SemiabelianVariety L) :
    augIdeal G = IsLocalRing.maximalIdeal (idStalk G) := by
  dsimp only [augIdeal, idAug]
  change Ideal.comap (Scheme.stalkClosedPointTo (R := .of L) (idSection G)).hom ⊥ = _
  rw [← IsLocalRing.maximalIdeal_eq_bot (R := L)]
  exact IsLocalRing.maximalIdeal_comap (Scheme.stalkClosedPointTo (R := .of L) (idSection G)).hom

/-- Induced local ring homomorphism `𝒪_{H, e_H} ⟶ 𝒪_{G, e_G}` on identity stalks. -/
noncomputable def idStalkMap {G H : SemiabelianVariety L} (f : Hom G H) :
    idStalk H ⟶ idStalk G :=
  (H.toGroupScheme.X.left.presheaf.stalkCongr
    (Inseparable.of_eq (map_idPt f).symm)).hom ≫ (f.hom.hom.left).stalkMap (idPt G)

/-- Generic scheme-theoretic kernel `G ×_{f, H, e_H} Spec L` of `f : G ⟶ H` in
`Over (Spec (.of L))`. -/
noncomputable def kerObj {G H : SemiabelianVariety L} (f : Hom G H) : Over (Spec (.of L)) :=
  pullback f.hom.hom η[H.toGroupScheme.X]

/-- Canonical monomorphism `ker(f) ⟶ G` in `Over (Spec (.of L))`. -/
noncomputable def kerHom {G H : SemiabelianVariety L} (f : Hom G H) :
    kerObj f ⟶ G.toGroupScheme.X :=
  pullback.fst f.hom.hom η[H.toGroupScheme.X]

/-- `(kerObj f, kerHom f)` forms the pullback square defining the scheme-theoretic kernel of `f`. -/
theorem isPullback_ker {G H : SemiabelianVariety L} (f : Hom G H) :
    IsPullback (kerHom f) (toUnit (kerObj f)) f.hom.hom η[H.toGroupScheme.X] := by
  have hsnd : pullback.snd f.hom.hom η[H.toGroupScheme.X] = toUnit (kerObj f) :=
    toUnit_unique _ _
  exact hsnd ▸ IsPullback.of_hasPullback f.hom.hom η[H.toGroupScheme.X]

/-- The identity section `Spec L ⟶ ker(f)` induced by `e_G ≫ f = e_H`. -/
noncomputable def kerId {G H : SemiabelianVariety L} (f : Hom G H) :
    𝟙_ (Over (Spec (.of L))) ⟶ kerObj f :=
  pullback.lift η[G.toGroupScheme.X] (𝟙 _) (by rw [IsMonHom.one_hom, Category.id_comp])

@[simp]
lemma kerId_kerHom {G H : SemiabelianVariety L} (f : Hom G H) :
    kerId f ≫ kerHom f = η[G.toGroupScheme.X] :=
  pullback.lift_fst _ _ _

/-- Generic scheme-theoretic kernel containment `ker(f) ⊆ ker(g)` as subschemes of `G`. -/
def KerLe {G H M : SemiabelianVariety L} (f : Hom G H) (g : Hom G M) : Prop :=
  ∃ k : kerObj f ⟶ kerObj g, k ≫ kerHom g = kerHom f

/-- Scheme-theoretic kernel containment `ker(f) ⊆ ker(g)` holds if and only if the restriction
of `g` to `ker(f)` equals the trivial morphism `toUnit (kerObj f) ≫ η[M]`. -/
theorem kerLe_iff {G H M : SemiabelianVariety L} (f : Hom G H) (g : Hom G M) :
    KerLe f g ↔ kerHom f ≫ g.hom.hom = toUnit (kerObj f) ≫ η[M.toGroupScheme.X] := by
  constructor
  · rintro ⟨k, hk⟩
    rw [← hk, Category.assoc]
    dsimp only [kerObj, kerHom] at k ⊢
    rw [pullback.condition, ← Category.assoc,
      toUnit_unique (k ≫ pullback.snd g.hom.hom η[M.toGroupScheme.X]) (toUnit _)]
  · intro h
    exact ⟨pullback.lift (kerHom f) (toUnit (kerObj f)) h, pullback.lift_fst _ _ _⟩

end SchemeKernel

end SemiabelianVariety

/-! ## Nilpotence of the augmentation ideal and annihilation of finite local kernels -/

section FiniteLocalAlgebra

private lemma le_pow_of_two_le {p : ℕ} (hp : 2 ≤ p) : ∀ n : ℕ, n ≤ p ^ n
  | 0 => Nat.zero_le _
  | n + 1 => by
      have ih := le_pow_of_two_le hp n
      have hpos : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
      calc n + 1 ≤ p ^ n + p ^ n := by omega
        _ = 2 * p ^ n := (two_mul (p ^ n)).symm
        _ ≤ p * p ^ n := Nat.mul_le_mul_right (p ^ n) hp
        _ = p ^ (n + 1) := (pow_succ' p n).symm

/-- For any finite local `L`-algebra `A` and prime `p`, `A` is Artinian, its maximal ideal
(which equals the kernel of any `L`-algebra augmentation `A →ₐ[L] L`) is nilpotent, and there
exists a uniform exponent `n` such that `x ^ (p ^ n) = 0` for every `x ∈ maximalIdeal A`. -/
theorem exists_frobenius_pow_eq_zero_of_finite_local
    (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    (A : Type) [CommRing A] [Algebra L A] [Module.Finite L A] [IsLocalRing A] :
    ∃ n : ℕ, ∀ x ∈ IsLocalRing.maximalIdeal A, x ^ (p ^ n) = 0 := by
  have : IsArtinianRing A := IsArtinianRing.of_finite L A
  have hnil : IsNilpotent (IsLocalRing.maximalIdeal A) := by
    rw [← IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨n, hn⟩ := hnil
  refine ⟨n, fun x hx => ?_⟩
  have hxn : x ^ n = 0 := by
    have hmem : x ^ n ∈ (⊥ : Ideal A) := by
      rw [← Ideal.zero_eq_bot, ← hn]
      exact Ideal.pow_mem_pow hx n
    exact Ideal.mem_bot.mp hmem
  have hle : n ≤ p ^ n := le_pow_of_two_le (Fact.out : p.Prime).two_le n
  rw [← Nat.add_sub_of_le hle, pow_add, hxn, zero_mul]

/-- Every prime ideal of a finite local `L`-algebra `A` equals `closedPoint A`. -/
lemma eq_closedPoint_of_finite_local
    (L : Type) [Field L] (A : Type) [CommRing A] [Algebra L A] [Module.Finite L A] [IsLocalRing A]
    (q : PrimeSpectrum A) : q = IsLocalRing.closedPoint A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite L A
  have : q.asIdeal.IsPrime := q.isPrime
  exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime q.asIdeal))

/-- Induced `L`-algebra augmentation `ε : A →ₐ[L] L` on a finite local coordinate model of
`kerObj u`, together with identification of its augmentation ideal `ker ε` with
`IsLocalRing.maximalIdeal A`. -/
noncomputable def kerModelAug {L : Type} [Field L] {G H : SemiabelianVariety L}
    (u : SemiabelianVariety.Hom G H)
    {A : Type} [CommRing A] [Algebra L A]
    (iso : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L A))) ≅
      SemiabelianVariety.kerObj u) :
    A →ₐ[L] L where
  toRingHom :=
    (Spec.preimage ((SemiabelianVariety.kerId u ≫ iso.inv).left :
      Spec (.of L) ⟶ Spec (.of A))).hom
  commutes' c := by
    have hw : ((SemiabelianVariety.kerId u ≫ iso.inv).left : Spec (.of L) ⟶ Spec (.of A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap L A)) = 𝟙 (Spec (.of L)) :=
      (SemiabelianVariety.kerId u ≫ iso.inv).w
    have hpre : CommRingCat.ofHom (algebraMap L A) ≫
        Spec.preimage ((SemiabelianVariety.kerId u ≫ iso.inv).left :
          Spec (.of L) ⟶ Spec (.of A)) = 𝟙 (CommRingCat.of L) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
      exact hw
    exact congrArg (fun φ : CommRingCat.of L ⟶ CommRingCat.of L => φ.hom c) hpre

theorem ker_kerModelAug_eq_maximalIdeal {L : Type} [Field L] {G H : SemiabelianVariety L}
    (u : SemiabelianVariety.Hom G H)
    {A : Type} [CommRing A] [Algebra L A] [IsLocalRing A]
    (iso : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L A))) ≅
      SemiabelianVariety.kerObj u) :
    RingHom.ker (kerModelAug u iso).toRingHom = IsLocalRing.maximalIdeal A :=
  IsLocalRing.ker_eq_maximalIdeal (kerModelAug u iso).toRingHom
    (fun c => ⟨algebraMap L A c, (kerModelAug u iso).commutes c⟩)

set_option backward.isDefEq.respectTransparency.types false in
private lemma stalkCongr_comp_stalkClosedPointTo_comp
    {X Y : Scheme} {A : Type} [CommRing A] [IsLocalRing A]
    (j : Spec (.of A) ⟶ X) (g : X ⟶ Y) {x₀ : X} {y₀ : Y}
    (hj : j (IsLocalRing.closedPoint A) = x₀) (hg : g x₀ = y₀) :
    (Y.presheaf.stalkCongr
      (Inseparable.of_eq (by rw [Scheme.Hom.comp_apply, hj, hg] :
        (j ≫ g) (IsLocalRing.closedPoint A) = y₀).symm)).hom ≫
        Scheme.stalkClosedPointTo (R := .of A) (j ≫ g) =
    (Y.presheaf.stalkCongr (Inseparable.of_eq hg.symm)).hom ≫ g.stalkMap x₀ ≫
      (X.presheaf.stalkCongr (Inseparable.of_eq hj.symm)).hom ≫
        Scheme.stalkClosedPointTo (R := .of A) j := by
  subst hj; subst hg
  simp [Scheme.stalkClosedPointTo_comp]

private noncomputable def baseToStalk {L : Type} [Field L] {X : Scheme}
    (s : X ⟶ Spec (.of L)) (x : X) : CommRingCat.of L ⟶ X.presheaf.stalk x :=
  (Scheme.ΓSpecIso (.of L)).inv ≫ (Spec (.of L)).presheaf.germ ⊤ (s x) trivial ≫ s.stalkMap x

private lemma baseToStalk_stalkCongr {L : Type} [Field L] {X : Scheme}
    (s : X ⟶ Spec (.of L)) {x y : X} (h : x = y) :
    baseToStalk s x ≫ (X.presheaf.stalkCongr (Inseparable.of_eq h)).hom = baseToStalk s y := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency.types false in
private lemma baseToStalk_comp_stalkClosedPointTo {L : Type} [Field L] {X : Scheme}
    (s : X ⟶ Spec (.of L)) {S : CommRingCat} [IsLocalRing S]
    (φ : CommRingCat.of L ⟶ S) (f : Spec S ⟶ X) (hf : f ≫ s = Spec.map φ) :
    baseToStalk s (f (IsLocalRing.closedPoint S)) ≫ Scheme.stalkClosedPointTo f = φ := by
  let M : (Spec S ⟶ Spec (.of L)) → (Γ(Spec (.of L), ⊤) ⟶ S) := fun g =>
    (Spec (.of L)).presheaf.germ ⊤ (g (IsLocalRing.closedPoint S)) trivial ≫
      Scheme.stalkClosedPointTo g
  have hM : M (f ≫ s) = M (Spec.map φ) := congrArg M hf
  dsimp only [M] at hM
  rw [Scheme.stalkClosedPointTo_comp, Scheme.germ_stalkClosedPointTo_Spec] at hM
  have hM' := congrArg ((Scheme.ΓSpecIso (.of L)).inv ≫ ·) hM
  dsimp only [baseToStalk]
  rw [Category.assoc, Category.assoc]
  rw [Iso.inv_hom_id_assoc] at hM'
  exact hM'

set_option backward.isDefEq.respectTransparency.types false in
/-- Two `Spec L`-morphisms `Spec A ⟶ X` from a local `L`-algebra `A` sending `closedPoint A` to
the section point `x₀ = e (closedPoint L)` coincide whenever both induced stalk homomorphisms
annihilate the augmentation ideal `ker(stalkClosedPointTo e)`. -/
private theorem spec_over_ext_of_map_augIdeal_eq_zero
    {L : Type} [Field L] {A : Type} [CommRing A] [IsLocalRing A] [Algebra L A]
    {X : Scheme} (s : X ⟶ Spec (.of L)) (e : Spec (.of L) ⟶ X) (hes : e ≫ s = 𝟙 (Spec (.of L)))
    (f₁ f₂ : Spec (.of A) ⟶ X)
    (hf₁ : f₁ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap L A)))
    (hf₂ : f₂ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap L A)))
    (hp₁ : f₁ (IsLocalRing.closedPoint A) = e (IsLocalRing.closedPoint L))
    (hp₂ : f₂ (IsLocalRing.closedPoint A) = e (IsLocalRing.closedPoint L))
    (hk₁ : ∀ z ∈ RingHom.ker (Scheme.stalkClosedPointTo (R := .of L) e).hom,
      ((X.presheaf.stalkCongr (Inseparable.of_eq hp₁.symm)).hom ≫
        Scheme.stalkClosedPointTo (R := .of A) f₁).hom z = 0)
    (hk₂ : ∀ z ∈ RingHom.ker (Scheme.stalkClosedPointTo (R := .of L) e).hom,
      ((X.presheaf.stalkCongr (Inseparable.of_eq hp₂.symm)).hom ≫
        Scheme.stalkClosedPointTo (R := .of A) f₂).hom z = 0) :
    f₁ = f₂ := by
  let x₀ : X := e (IsLocalRing.closedPoint L)
  let ε : X.presheaf.stalk x₀ ⟶ .of L := Scheme.stalkClosedPointTo (R := .of L) e
  let ψ₁ : X.presheaf.stalk x₀ ⟶ .of A :=
    (X.presheaf.stalkCongr (Inseparable.of_eq hp₁.symm)).hom ≫
      Scheme.stalkClosedPointTo (R := .of A) f₁
  let ψ₂ : X.presheaf.stalk x₀ ⟶ .of A :=
    (X.presheaf.stalkCongr (Inseparable.of_eq hp₂.symm)).hom ≫
      Scheme.stalkClosedPointTo (R := .of A) f₂
  have hret : baseToStalk s x₀ ≫ ε = 𝟙 (CommRingCat.of L) :=
    baseToStalk_comp_stalkClosedPointTo s (𝟙 (CommRingCat.of L)) e (by rw [hes, ← Spec.map_id])
  have hψ₁ : baseToStalk s x₀ ≫ ψ₁ = CommRingCat.ofHom (algebraMap L A) := by
    dsimp only [ψ₁]
    rw [← Category.assoc, baseToStalk_stalkCongr s hp₁.symm]
    exact baseToStalk_comp_stalkClosedPointTo s _ f₁ hf₁
  have hψ₂ : baseToStalk s x₀ ≫ ψ₂ = CommRingCat.ofHom (algebraMap L A) := by
    dsimp only [ψ₂]
    rw [← Category.assoc, baseToStalk_stalkCongr s hp₂.symm]
    exact baseToStalk_comp_stalkClosedPointTo s _ f₂ hf₂
  have hψ_eq : ψ₁ = ψ₂ := by
    ext r
    let c : L := ε.hom r
    let z : X.presheaf.stalk x₀ := r - (baseToStalk s x₀).hom c
    have hz : z ∈ RingHom.ker ε.hom := by
      change ε.hom (r - (baseToStalk s x₀).hom c) = 0
      rw [map_sub, show ε.hom ((baseToStalk s x₀).hom c) = (baseToStalk s x₀ ≫ ε).hom c from rfl,
        hret]
      exact sub_self c
    have hr : r = (baseToStalk s x₀).hom c + z := (add_sub_cancel _ _).symm
    have hc₁ : ψ₁.hom ((baseToStalk s x₀).hom c) = algebraMap L A c :=
      congrArg (fun φ : CommRingCat.of L ⟶ CommRingCat.of A => φ.hom c) hψ₁
    have hc₂ : ψ₂.hom ((baseToStalk s x₀).hom c) = algebraMap L A c :=
      congrArg (fun φ : CommRingCat.of L ⟶ CommRingCat.of A => φ.hom c) hψ₂
    rw [hr, map_add, map_add, hc₁, hc₂, hk₁ z hz, hk₂ z hz]
  apply (SpecToEquivOfLocalRing X (.of A)).injective
  refine SpecToEquivOfLocalRing_eq_iff.mpr ⟨hp₁.trans hp₂.symm, ?_⟩
  change Scheme.stalkClosedPointTo (R := .of A) f₁ =
    (X.presheaf.stalkCongr (Inseparable.of_eq (hp₁.trans hp₂.symm))).hom ≫
      Scheme.stalkClosedPointTo (R := .of A) f₂
  have hcancel := congrArg ((X.presheaf.stalkCongr (Inseparable.of_eq hp₁)).hom ≫ ·) hψ_eq
  dsimp only [ψ₁, ψ₂] at hcancel
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_comp_assoc,
    TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] at hcancel ⊢
  exact hcancel

end FiniteLocalAlgebra

/-! ## Standard scheme inputs and proof of the §5 Lemma 5.1 radicial step -/

/-- Standard scheme-theoretic and group-scheme inputs for the radicial Frobenius factorization
of §5, Lemma 5.1:
* `exists_finite_local_kernel`: a homomorphism of semiabelian varieties over `L = L̄` bijective on
  `L`-points has a finite local scheme-theoretic kernel `Spec A` (Stacks Project, Tag 06LH, applied to the zero-dimensional kernel).
* `exists_relative_frobenius`: for any constant semiabelian variety `C` over `L` (`char L = p`) and
  `n : ℕ`, the `n`-fold relative Frobenius `F : C ⟶ C'` onto the `p^n`-Frobenius twist `C'` has
  constant target `C'`, is bijective on `L`-points, and sends `augIdeal C'` into the ideal of
  `𝒪_{C, e_C}` generated by `p^n`-th powers of `augIdeal C` (Milne, Algebraic Groups, relative Frobenius, pp. 47–48).
* `exists_factor_of_kerLe`: fppf group-scheme quotient descent — if `u : G ⟶ H` is surjective on
  `L`-points and `ker(u) ⊆ ker(g)` scheme-theoretically (`SemiabelianVariety.KerLe u g`), then `g`
  factors through `u` (Milne, Algebraic Groups, Theorems 5.14 and 5.39). -/
structure RadicialInputs (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]
    (B : GroupFacts p L) : Prop where
  /-- Finite local coordinate `L`-algebra model `Spec A ≅ ker(u)` for the scheme-theoretic kernel
  of a homomorphism `u` bijective on `L`-points (Stacks Project, Tag 06LH, applied to the zero-dimensional kernel). -/
  exists_finite_local_kernel :
    ∀ {G H : SemiabelianVariety L} (u : SemiabelianVariety.Hom G H),
      Function.Bijective (SemiabelianVariety.mapPoints u) →
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra L A) (_ : Module.Finite L A) (_ : IsLocalRing A),
        Nonempty (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L A))) ≅
          SemiabelianVariety.kerObj u)
  /-- Iterated relative Frobenius `F : C ⟶ C'` of a constant semiabelian variety `C`: the twist
  `C'` is constant, `F` is bijective on `L`-points, and `idStalkMap F` sends `augIdeal C'` into
  the ideal spanned by `p^n`-th powers of `augIdeal C` (Milne, Algebraic Groups, relative Frobenius, pp. 47–48). -/
  exists_relative_frobenius :
    ∀ (C : SemiabelianVariety L), C.IsConstant p → ∀ (n : ℕ),
      ∃ (C' : SemiabelianVariety L) (F : SemiabelianVariety.Hom C C'),
        C'.IsConstant p ∧
        Function.Bijective (SemiabelianVariety.mapPoints F) ∧
        ∀ z ∈ SemiabelianVariety.augIdeal C',
          (SemiabelianVariety.idStalkMap F).hom z ∈
            Ideal.span ((fun y : SemiabelianVariety.idStalk C => y ^ (p ^ n)) ''
              (SemiabelianVariety.augIdeal C : Set (SemiabelianVariety.idStalk C)))
  /-- Scheme-theoretic kernel criterion for fppf quotient descent: a homomorphism `g` whose
  scheme-theoretic kernel contains that of a homomorphism `u` surjective on `L`-points factors
  through `u` (Milne, Algebraic Groups, Theorems 5.14 and 5.39). -/
  exists_factor_of_kerLe :
    ∀ {G H M : SemiabelianVariety L}
      (u : SemiabelianVariety.Hom G H) (g : SemiabelianVariety.Hom G M),
      Function.Surjective (SemiabelianVariety.mapPoints u) →
      SemiabelianVariety.KerLe u g →
      ∃ v : SemiabelianVariety.Hom H M, u ≫ v = g

set_option backward.isDefEq.respectTransparency.types false in
private theorem kerLe_of_finite_local_frobenius
    {p : ℕ} [Fact p.Prime] {L : Type} [Field L] {C U C' : SemiabelianVariety L}
    (u : SemiabelianVariety.Hom C U) (F : SemiabelianVariety.Hom C C')
    {A : Type} [CommRing A] [Algebra L A] [Module.Finite L A] [IsLocalRing A]
    (iso : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L A))) ≅
      SemiabelianVariety.kerObj u)
    {n : ℕ} (hn_aug : ∀ x ∈ RingHom.ker (kerModelAug u iso).toRingHom, x ^ (p ^ n) = 0)
    (hF_aug : ∀ z ∈ SemiabelianVariety.augIdeal C',
      (SemiabelianVariety.idStalkMap F).hom z ∈
        Ideal.span ((fun y : SemiabelianVariety.idStalk C => y ^ (p ^ n)) ''
          (SemiabelianVariety.augIdeal C : Set (SemiabelianVariety.idStalk C)))) :
    SemiabelianVariety.KerLe u F := by
  rw [SemiabelianVariety.kerLe_iff]
  rw [← cancel_epi iso.hom]
  apply Over.OverMorphism.ext
  let α : CommRingCat.of L ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap L A)
  let jOver : Over.mk (Spec.map α) ⟶ C.toGroupScheme.X :=
    iso.hom ≫ SemiabelianVariety.kerHom u
  let j : Spec (.of A) ⟶ C.toGroupScheme.X.left := jOver.left
  have hj_pt : j (IsLocalRing.closedPoint A) = SemiabelianVariety.idPt C := by
    let σ := SemiabelianVariety.kerId u ≫ iso.inv
    have hσ_pt : (σ.left : Spec (.of L) ⟶ Spec (.of A)) (IsLocalRing.closedPoint L) =
        IsLocalRing.closedPoint A :=
      eq_closedPoint_of_finite_local L A
        ((σ.left : Spec (.of L) ⟶ Spec (.of A)) (IsLocalRing.closedPoint L))
    have hcomp : σ ≫ jOver = η[C.toGroupScheme.X] := by
      dsimp only [σ, jOver]
      rw [Category.assoc, Iso.inv_hom_id_assoc, SemiabelianVariety.kerId_kerHom]
    have hpt := congrArg (fun m : 𝟙_ (Over (Spec (.of L))) ⟶ C.toGroupScheme.X =>
      (m.left : Spec (.of L) ⟶ C.toGroupScheme.X.left) (IsLocalRing.closedPoint L)) hcomp
    change j ((σ.left : Spec (.of L) ⟶ Spec (.of A)) (IsLocalRing.closedPoint L)) =
        SemiabelianVariety.idPt C at hpt
    rwa [hσ_pt] at hpt
  have htoUnit : (iso.hom ≫ toUnit (SemiabelianVariety.kerObj u)).left = Spec.map α := by
    have hu_eq : iso.hom ≫ toUnit (SemiabelianVariety.kerObj u) =
        Over.homMk (Spec.map α) (Category.comp_id _) :=
      toUnit_unique _ _
    exact congrArg Over.Hom.left hu_eq
  change (j ≫ F.hom.hom.left) =
    (iso.hom ≫ toUnit (SemiabelianVariety.kerObj u)).left ≫ SemiabelianVariety.idSection C'
  rw [htoUnit]
  have hp₁ : (j ≫ F.hom.hom.left) (IsLocalRing.closedPoint A) =
      SemiabelianVariety.idPt C' := by
    rw [Scheme.Hom.comp_apply, hj_pt, SemiabelianVariety.map_idPt]
  have hq : Spec.map α (IsLocalRing.closedPoint A) = IsLocalRing.closedPoint L :=
    Subsingleton.elim _ _
  have hp₂ : (Spec.map α ≫ SemiabelianVariety.idSection C') (IsLocalRing.closedPoint A) =
      SemiabelianVariety.idPt C' := by
    rw [Scheme.Hom.comp_apply, hq]; rfl
  refine spec_over_ext_of_map_augIdeal_eq_zero C'.toGroupScheme.X.hom
    (SemiabelianVariety.idSection C') (SemiabelianVariety.idSection_comp_hom C')
    (j ≫ F.hom.hom.left) (Spec.map α ≫ SemiabelianVariety.idSection C')
    (jOver ≫ F.hom.hom).w
    (by rw [Category.assoc, SemiabelianVariety.idSection_comp_hom, Category.comp_id])
    hp₁ hp₂ ?_ ?_
  · intro z hz
    have hst := congrArg (fun φ : SemiabelianVariety.idStalk C' ⟶ .of A => φ.hom z)
      (stalkCongr_comp_stalkClosedPointTo_comp j F.hom.hom.left hj_pt
        (SemiabelianVariety.map_idPt F))
    refine hst.trans ?_
    let θ : SemiabelianVariety.idStalk C ⟶ .of A :=
      (C.toGroupScheme.X.left.presheaf.stalkCongr (Inseparable.of_eq hj_pt.symm)).hom ≫
        Scheme.stalkClosedPointTo (R := .of A) j
    change θ.hom ((SemiabelianVariety.idStalkMap F).hom z) = 0
    have hspan : Ideal.span ((fun y : SemiabelianVariety.idStalk C => y ^ (p ^ n)) ''
        (SemiabelianVariety.augIdeal C : Set (SemiabelianVariety.idStalk C))) ≤
          RingHom.ker θ.hom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [SemiabelianVariety.augIdeal_eq_maximalIdeal] at hy
      have hθ_loc : IsLocalHom θ.hom := by
        dsimp only [θ]
        rw [CommRingCat.hom_comp]
        have : IsLocalHom ((C.toGroupScheme.X.left.presheaf.stalkCongr
            (Inseparable.of_eq hj_pt.symm)).hom).hom :=
          isLocalHom_of_isIso _
        exact RingHom.isLocalHom_comp _ _
      have hθy : θ.hom y ∈ RingHom.ker (kerModelAug u iso).toRingHom := by
        rw [ker_kerModelAug_eq_maximalIdeal u iso]
        exact map_nonunit θ.hom y hy
      change θ.hom (y ^ (p ^ n)) = 0
      rw [map_pow]
      exact hn_aug (θ.hom y) hθy
    exact hspan (hF_aug z hz)
  · intro z hz
    have hst := congrArg (fun φ : SemiabelianVariety.idStalk C' ⟶ .of A => φ.hom z)
      (stalkCongr_comp_stalkClosedPointTo_comp (Spec.map α)
        (SemiabelianVariety.idSection C') hq rfl)
    refine hst.trans ?_
    let β : (Spec (.of L)).presheaf.stalk (IsLocalRing.closedPoint (CommRingCat.of L)) ⟶ .of A :=
      ((Spec (.of L)).presheaf.stalkCongr (Inseparable.of_eq hq.symm)).hom ≫
        Scheme.stalkClosedPointTo (R := .of A) (Spec.map α)
    have hfac :
        (C'.toGroupScheme.X.left.presheaf.stalkCongr (Inseparable.refl _)).hom ≫
          (SemiabelianVariety.idSection C').stalkMap
            (IsLocalRing.closedPoint (CommRingCat.of L)) ≫ β =
        SemiabelianVariety.idAug C' ≫ (stalkClosedPointIso (.of L)).inv ≫ β := by
      simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
        Category.id_comp]
      let m := (SemiabelianVariety.idSection C').stalkMap
        (IsLocalRing.closedPoint (CommRingCat.of L))
      exact ((Category.assoc m (stalkClosedPointIso (.of L)).hom
        ((stalkClosedPointIso (.of L)).inv ≫ β)).trans
          (congrArg (m ≫ ·) (Iso.hom_inv_id_assoc (stalkClosedPointIso (.of L)) β))).symm
    have hfac_z := congrArg (fun φ : SemiabelianVariety.idStalk C' ⟶ .of A => φ.hom z) hfac
    refine hfac_z.trans ?_
    have hz0 : (SemiabelianVariety.idAug C').hom z = 0 := hz
    change ((stalkClosedPointIso (.of L)).inv ≫ β).hom ((SemiabelianVariety.idAug C').hom z) = 0
    rw [hz0, map_zero]

/-- **Radicial Frobenius factorization (§5, Lemma 5.1):**
If `u : C ⟶ U` is a homomorphism from a constant semiabelian variety `C` that is bijective on
`L`-points, then a supplied map `F : C ⟶ C'` with the relative Frobenius properties kills the finite local
scheme-theoretic kernel `ker(u)` and descends via `u` to `v : U ⟶ C'`, with `C'` constant, `u ≫ v`
bijective on `L`-points, and `u ≫ v` mapping constant closed subsets of `C` to constant closed
subsets of `C'`. -/
theorem RadicialInputs.factors {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L]
    [CharP L p] {B : GroupFacts p L} (D : RadicialInputs p L B) (M : ConstantModels p L) :
    ∀ {C U : SemiabelianVariety L} (u : SemiabelianVariety.Hom C U),
      C.IsConstant p → Function.Bijective (SemiabelianVariety.mapPoints u) →
      ∃ (C' : SemiabelianVariety L) (v : SemiabelianVariety.Hom U C'),
        C'.IsConstant p ∧ Function.Bijective (SemiabelianVariety.mapPoints (u ≫ v)) ∧
        ∀ Y ∈ SemiabelianVariety.ConstClosed p C,
          SemiabelianVariety.mapPoints (u ≫ v) '' Y ∈ SemiabelianVariety.ConstClosed p C' := by
  intro C U u hC hu
  obtain ⟨A, instCR, instAlg, instFin, instLoc, ⟨iso⟩⟩ := D.exists_finite_local_kernel u hu
  let _ := instCR; let _ := instAlg; let _ := instFin; let _ := instLoc
  -- Nilpotence of the maximal / augmentation ideal of the finite local kernel algebra `A`
  obtain ⟨n, hn⟩ := exists_frobenius_pow_eq_zero_of_finite_local p L A
  have hn_aug : ∀ x ∈ RingHom.ker (kerModelAug u iso).toRingHom, x ^ (p ^ n) = 0 := by
    rw [ker_kerModelAug_eq_maximalIdeal u iso]
    exact hn
  -- Choose the `n`-fold relative Frobenius `F : C ⟶ C'` and prove it kills `ker(u)`
  obtain ⟨C', F, hC', hF_bij, hF_aug⟩ := D.exists_relative_frobenius C hC n
  have hKerLe : SemiabelianVariety.KerLe u F :=
    kerLe_of_finite_local_frobenius u F iso hn_aug hF_aug
  -- Fppf quotient descent produces `v : U ⟶ C'` with `u ≫ v = F`
  obtain ⟨v, huv⟩ := D.exists_factor_of_kerLe u F hu.2 hKerLe
  have hbij : Function.Bijective (SemiabelianVariety.mapPoints (u ≫ v)) := by
    rwa [huv]
  refine ⟨C', v, hC', hbij, ?_⟩
  -- For `Y ∈ ConstClosed p C`, `u ≫ v` has finite (trivial) pointwise kernel, so its image is closed
  intro Y hY
  have hker_fin : (SemiabelianVariety.mapPoints (u ≫ v)).ker.carrier.Finite := by
    refine (Set.finite_singleton (0 : SemiabelianVariety.RationalPoints C)).subset ?_
    intro x hx
    have hx0 : SemiabelianVariety.mapPoints (u ≫ v) x =
        SemiabelianVariety.mapPoints (u ≫ v) 0 := by
      rw [map_zero]; exact hx
    exact Set.mem_singleton_iff.mpr (hbij.1 hx0)
  have hclosed_Y : IsClosed Y := SemiabelianVariety.isClosed_of_constClosed p C Y hY
  have hclosed_im : IsClosed (SemiabelianVariety.mapPoints (u ≫ v) '' Y) :=
    B.isClosedMap_of_finite_ker (u ≫ v) hker_fin Y hclosed_Y
  have hconst_cl :
      closure (SemiabelianVariety.mapPoints (u ≫ v) '' Y) ∈
        SemiabelianVariety.ConstClosed p C' :=
    M.image (u ≫ v) hC hC' Y hY
  rwa [hclosed_im.closure_eq] at hconst_cl

end OrdinaryML.Honest
