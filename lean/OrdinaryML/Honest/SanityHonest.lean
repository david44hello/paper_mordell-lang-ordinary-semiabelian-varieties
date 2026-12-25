-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.LocalScheme
public import OrdinaryML.Honest.SchemeWorld
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Instances.ZMod

/-!
# Non-Trivial Honest Joint-Consistency Examples

This module constructs **genuine, non-trivial scheme-theoretic and formal-group examples**
satisfying the hypotheses of our honest main theorems (not merely the `g = 0`, `Unit` model):

1. `mulFormalGroupLaw O : FormalGroupLaw O (Fin 1)`:
   the **1-dimensional multiplicative formal group law** `F(X, Y) = X + Y + X * Y`.
2. `zeroAbelianVariety F : AbelianVariety F` and `splitTorusSemiabelian F r : SemiabelianVariety F`:
   genuine Mathlib semiabelian varieties `𝔾ₘʳ = Spec F[ℤʳ]` for every `r : ℕ`, in particular
   the **1-dimensional multiplicative torus `gmSemiabelian F`** (`r = 1`), proved unconditionally.
3. `gmChart p`: a **genuine 1-dimensional `ConstantFormalChart`** on `gmSemiabelian (LocalKbar (ZMod p))`
   with coordinate ring `A = R[T, T⁻¹]` (`AddMonoidAlgebra (PowerSeries (ZMod p)) (Fin 1 → ℤ)`),
   formal completion `θ : T ↦ 1 + Z₀`, and injective formal-point embedding `emb : 𝒫(R_∞) ↪ 𝔾ₘ(K̄)`
   sending `z ↦ 1 + z`.
4. `sanity_theorem_B_gm`: **non-trivial 1-dimensional instantiation of `theorem_B_honest`** on
   `𝔾ₘ` with `Φ = mulFormalGroupLaw (ZMod p)` and the **non-zero, infinite** compact finitely
   generated `F`-stable `ℤ_p`-module `M = ℤ_p · ⟨t⟩ ⊆ 𝒫(R)` (where `F(t) = t^p = p • t ∈ M`
   in characteristic `p`!).
5. `#print axioms` confirming strictly `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open scoped PowerSeries.WithPiTopology TensorProduct

namespace OrdinaryML.Honest.Sanity

/-! ## 1. The genuine 1-dimensional multiplicative formal group law `F(X, Y) = X + Y + X * Y` -/

/-- The 1-dimensional multiplicative formal group law `𝔾̂ₘ`: `F(X, Y) = X + Y + X * Y`. -/
noncomputable def mulFormalGroupLaw (O : Type*) [CommRing O] : FormalGroupLaw O (Fin 1) where
  F _ :=
    MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.X (Sum.inr 0) +
      MvPowerSeries.X (Sum.inl 0) * MvPowerSeries.X (Sum.inr 0)
  zero_constantCoeff _ := by simp
  add_zero' i := by
    fin_cases i
    have h := FormalGroupLaw.hasSubst_unitR (O := O) (ι := Fin 1)
    rw [← MvPowerSeries.substAlgHom_apply h, map_add, map_add, map_mul,
      MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_X h, MvPowerSeries.subst_X h]
    simp
  zero_add' i := by
    fin_cases i
    have h := FormalGroupLaw.hasSubst_unitL (O := O) (ι := Fin 1)
    rw [← MvPowerSeries.substAlgHom_apply h, map_add, map_add, map_mul,
      MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_X h, MvPowerSeries.subst_X h]
    simp
  comm' i := by
    fin_cases i
    have h := FormalGroupLaw.hasSubst_swap (O := O) (ι := Fin 1)
    rw [← MvPowerSeries.substAlgHom_apply h, map_add, map_add, map_mul,
      MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_X h, MvPowerSeries.subst_X h]
    simp only [Sum.swap_inl, Sum.swap_inr]
    ring
  assoc' i := by
    fin_cases i
    let F : Fin 1 → MvPowerSeries (Fin 1 ⊕ Fin 1) O := fun _ =>
      MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.X (Sum.inr 0) +
        MvPowerSeries.X (Sum.inl 0) * MvPowerSeries.X (Sum.inr 0)
    have h12 := FormalGroupLaw.hasSubst_emb12 (O := O) (ι := Fin 1)
    have h23 := FormalGroupLaw.hasSubst_emb23 (O := O) (ι := Fin 1)
    have hL : MvPowerSeries.HasSubst (assocLeftFam F) := by
      refine MvPowerSeries.hasSubst_of_constantCoeff_zero ?_
      rintro (j | j)
      · exact MvPowerSeries.constantCoeff_subst_eq_zero h12
          (by rintro (a | b) <;> simp) (by simp [F])
      · exact MvPowerSeries.constantCoeff_X _
    have hR : MvPowerSeries.HasSubst (assocRightFam F) := by
      refine MvPowerSeries.hasSubst_of_constantCoeff_zero ?_
      rintro (j | j)
      · exact MvPowerSeries.constantCoeff_X _
      · exact MvPowerSeries.constantCoeff_subst_eq_zero h23
          (by rintro (a | b) <;> simp) (by simp [F])
    change MvPowerSeries.subst (assocLeftFam F) (F 0) = MvPowerSeries.subst (assocRightFam F) (F 0)
    rw [← MvPowerSeries.substAlgHom_apply hL, ← MvPowerSeries.substAlgHom_apply hR]
    simp only [F, map_add, map_mul, MvPowerSeries.substAlgHom_apply]
    rw [MvPowerSeries.subst_X hL, MvPowerSeries.subst_X hL,
      MvPowerSeries.subst_X hR, MvPowerSeries.subst_X hR]
    simp only [assocLeftFam, assocRightFam, Sum.elim_inl, Sum.elim_inr]
    rw [← MvPowerSeries.substAlgHom_apply h12, ← MvPowerSeries.substAlgHom_apply h23]
    simp only [F, map_add, map_mul, MvPowerSeries.substAlgHom_apply]
    rw [MvPowerSeries.subst_X h12, MvPowerSeries.subst_X h12,
      MvPowerSeries.subst_X h23, MvPowerSeries.subst_X h23]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring

/-! ## 2. Genuine Mathlib semiabelian varieties: `Spec F` and split tori `𝔾ₘʳ` -/

/-- The trivial 0-dimensional abelian variety `Spec F` over `F`. -/
noncomputable def zeroAbelianVariety (F : Type) [Field F] : AbelianVariety F where
  toOver := 𝟙_ (Over (Spec (.of F)))
  grp := inferInstance
  proper := by
    have : IsIso (𝟙_ (Over (Spec (.of F)))).hom := by
      change IsIso (𝟙 (Spec (.of F)))
      infer_instance
    infer_instance
  integral := by
    have : IsIso (𝟙_ (Over (Spec (.of F)))).hom := by
      change IsIso (𝟙 (Spec (.of F)))
      infer_instance
    refine ⟨fun {K} _ φ Z fst snd hpb => ?_⟩
    let e := hpb.isoPullback ≪≫ asIso (pullback.snd (𝟙_ (Over (Spec (.of F)))).hom φ)
    have : IsReduced Z := isReduced_of_isOpenImmersion e.hom
    have htop := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).symm
    have : IrreducibleSpace Z :=
      { isPreirreducible_univ := by
          rw [← Set.range_eq_univ.mpr htop.surjective, ← Set.image_univ]
          exact (IrreducibleSpace.isIrreducible_univ (Spec (.of K))).isPreirreducible.image _
            htop.continuous.continuousOn
        toNonempty := ⟨htop (IsLocalRing.closedPoint K)⟩ }
    exact isIntegral_of_irreducibleSpace_of_isReduced Z

/-- For any commutative ring `R` and `r : ℕ`, the Laurent polynomial algebra `R[ℤʳ]` is of finite
type over `R` (generated by `2r` units `T_i, T_i⁻¹`). -/
instance instFiniteTypeAddMonoidAlgebraInt (R : Type*) [CommRing R] (r : ℕ) :
    Algebra.FiniteType R (AddMonoidAlgebra R (Fin r → ℤ)) := by
  classical
  let e1 (i : Fin r) : Fin r → ℤ := Pi.single i (1 : ℤ)
  let em1 (i : Fin r) : Fin r → ℤ := Pi.single i (-1 : ℤ)
  let s : Finset (AddMonoidAlgebra R (Fin r → ℤ)) :=
    Finset.univ.image (fun i : Fin r => AddMonoidAlgebra.single (e1 i) (1 : R)) ∪
    Finset.univ.image (fun i : Fin r => AddMonoidAlgebra.single (em1 i) (1 : R))
  refine ⟨⟨s, eq_top_iff.mpr fun f _ => ?_⟩⟩
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact Subalgebra.zero_mem _
  | add f₁ f₂ h₁ h₂ => exact Subalgebra.add_mem _ (h₁ trivial) (h₂ trivial)
  | single m c =>
    have hsmul : AddMonoidAlgebra.single m c =
        c • AddMonoidAlgebra.single m (1 : R) := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul]
    refine Subalgebra.smul_mem _ ?_ c
    have hm : m = ∑ i : Fin r, m i • e1 i := by
      ext i
      simp [e1, Finset.sum_apply, Pi.single_apply]
    have hprod : AddMonoidAlgebra.single m (1 : R) =
        ∏ i : Fin r, AddMonoidAlgebra.single (m i • e1 i) (1 : R) := by
      conv_lhs => rw [hm]
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.one_def]
      | @insert i t hit ih =>
        rw [Finset.sum_insert hit, Finset.prod_insert hit, ← ih,
          AddMonoidAlgebra.single_mul_single, one_mul]
    rw [hprod]
    refine Subalgebra.prod_mem _ fun i _ => ?_
    have hpow_pos : ∀ n : ℕ,
        AddMonoidAlgebra.single ((n : ℤ) • e1 i) (1 : R) ∈
          Algebra.adjoin R (s : Set (AddMonoidAlgebra R (Fin r → ℤ))) := fun n => by
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_smul, ← AddMonoidAlgebra.one_def]
        exact Subalgebra.one_mem _
      | succ n ih =>
        have hstep : ((n + 1 : ℕ) : ℤ) • e1 i = (n : ℤ) • e1 i + e1 i := by
          ext j; by_cases hj : j = i <;> simp [e1, hj]
        rw [hstep, show AddMonoidAlgebra.single ((n : ℤ) • e1 i + e1 i) (1 : R) =
            AddMonoidAlgebra.single ((n : ℤ) • e1 i) 1 * AddMonoidAlgebra.single (e1 i) 1 by
          rw [AddMonoidAlgebra.single_mul_single, one_mul]]
        refine Subalgebra.mul_mem _ ih (Algebra.subset_adjoin ?_)
        exact Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    have hpow_neg : ∀ n : ℕ,
        AddMonoidAlgebra.single ((-(n : ℤ)) • e1 i) (1 : R) ∈
          Algebra.adjoin R (s : Set (AddMonoidAlgebra R (Fin r → ℤ))) := fun n => by
      induction n with
      | zero =>
        rw [Nat.cast_zero, neg_zero, zero_smul, ← AddMonoidAlgebra.one_def]
        exact Subalgebra.one_mem _
      | succ n ih =>
        have hstep : (-((n + 1 : ℕ) : ℤ)) • e1 i = (-(n : ℤ)) • e1 i + em1 i := by
          ext j; by_cases hj : j = i
          · simp [e1, em1, hj]; ring
          · simp [e1, em1, hj]
        rw [hstep, show AddMonoidAlgebra.single ((-(n : ℤ)) • e1 i + em1 i) (1 : R) =
            AddMonoidAlgebra.single ((-(n : ℤ)) • e1 i) 1 * AddMonoidAlgebra.single (em1 i) 1 by
          rw [AddMonoidAlgebra.single_mul_single, one_mul]]
        refine Subalgebra.mul_mem _ ih (Algebra.subset_adjoin ?_)
        exact Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    cases hmi : m i with
    | ofNat n => simpa using hpow_pos n
    | negSucc n =>
      have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      rw [this]
      exact hpow_neg (n + 1)

/-- Base-change `S`-algebra equivalence `S ⊗[R] R[G] ≃ₐ[S] S[G]`. -/
noncomputable def baseChangeAddMonoidAlgebraEquiv (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] (G : Type) [AddCommGroup G] :
    (S ⊗[R] AddMonoidAlgebra R G) ≃ₐ[S] AddMonoidAlgebra S G :=
  let toA : AddMonoidAlgebra R G →ₐ[R] AddMonoidAlgebra S G :=
    AddMonoidAlgebra.lift R (AddMonoidAlgebra S G) G
      { toFun := fun g => AddMonoidAlgebra.single (Multiplicative.toAdd g) (1 : S)
        map_one' := by
          change AddMonoidAlgebra.single (0 : G) (1 : S) = 1
          exact (AddMonoidAlgebra.one_def).symm
        map_mul' := fun g₁ g₂ => by
          change AddMonoidAlgebra.single (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) (1 : S) =
            AddMonoidAlgebra.single (Multiplicative.toAdd g₁) (1 : S) *
              AddMonoidAlgebra.single (Multiplicative.toAdd g₂) (1 : S)
          rw [AddMonoidAlgebra.single_mul_single, one_mul] }
  let toS : S →ₐ[R] AddMonoidAlgebra S G :=
    { algebraMap S (AddMonoidAlgebra S G) with
      commutes' := fun r => (IsScalarTower.algebraMap_apply R S (AddMonoidAlgebra S G) r).symm }
  let fwdR : (S ⊗[R] AddMonoidAlgebra R G) →ₐ[R] AddMonoidAlgebra S G :=
    Algebra.TensorProduct.lift toS toA (fun _ _ => Commute.all _ _)
  let fwd : (S ⊗[R] AddMonoidAlgebra R G) →ₐ[S] AddMonoidAlgebra S G :=
    { fwdR.toRingHom with
      commutes' := fun s => by
        change fwdR (s ⊗ₜ[R] 1) = algebraMap S (AddMonoidAlgebra S G) s
        dsimp only [fwdR]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl }
  let bwd : AddMonoidAlgebra S G →ₐ[S] (S ⊗[R] AddMonoidAlgebra R G) :=
    AddMonoidAlgebra.lift S (S ⊗[R] AddMonoidAlgebra R G) G
      { toFun := fun g => (1 : S) ⊗ₜ[R] AddMonoidAlgebra.single (Multiplicative.toAdd g) (1 : R)
        map_one' := by
          change (1 : S) ⊗ₜ[R] AddMonoidAlgebra.single (0 : G) (1 : R) = 1
          rw [← AddMonoidAlgebra.one_def]; rfl
        map_mul' := fun g₁ g₂ => by
          change (1 : S) ⊗ₜ[R]
              AddMonoidAlgebra.single (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) (1 : R) =
            ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single (Multiplicative.toAdd g₁) (1 : R)) *
            ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single (Multiplicative.toAdd g₂) (1 : R))
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, AddMonoidAlgebra.single_mul_single, one_mul] }
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro g
        simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, AddMonoidAlgebra.lift_single,
          one_smul]
        change fwdR ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g (1 : R)) = AddMonoidAlgebra.single g (1 : S)
        dsimp only [fwdR]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        simp [toA]
      · ext)
    (by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext; intro s
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        change bwd (fwd (algebraMap S (S ⊗[R] AddMonoidAlgebra R G) s)) =
          algebraMap S (S ⊗[R] AddMonoidAlgebra R G) s
        rw [AlgHom.commutes, AlgHom.commutes]
      · apply AddMonoidAlgebra.algHom_ext
        · intro g
          simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_restrictScalars',
            Algebra.TensorProduct.includeRight_apply]
          change bwd (fwdR ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g (1 : R))) =
            (1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g (1 : R)
          dsimp only [fwdR]
          rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
          simp [toA, bwd]
        · ext)

lemma baseChangeAddMonoidAlgebraEquiv_tmul_single (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] (G : Type) [AddCommGroup G] (g : G) :
    baseChangeAddMonoidAlgebraEquiv R S G ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g (1 : R)) =
      AddMonoidAlgebra.single g (1 : S) := by
  change (Algebra.TensorProduct.lift _ _ (fun _ _ => Commute.all _ _))
    ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g (1 : R)) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  simp

lemma baseChangeAddMonoidAlgebraEquiv_symm_single (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] (G : Type) [AddCommGroup G] (g : G) :
    (baseChangeAddMonoidAlgebraEquiv R S G).symm (AddMonoidAlgebra.single g (1 : S)) =
      (1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g (1 : R) := by
  change AddMonoidAlgebra.lift _ _ _ _ (AddMonoidAlgebra.single g 1) = _
  simp

/-- Base change of a split torus `𝔾ₘʳ` along `R → S` is isomorphic to `splitTorus S r`
as a group scheme over `S`. -/
noncomputable def baseChangeSplitTorusIso (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (r : ℕ) :
    GroupScheme.baseChange (algebraMap R S) (GroupScheme.splitTorus R r) ≅
      GroupScheme.splitTorus S r := by
  let eAlg : (S ⊗[R] AddMonoidAlgebra R (Fin r → ℤ)) ≃ₐ[S]
      AddMonoidAlgebra S (Fin r → ℤ) :=
    baseChangeAddMonoidAlgebraEquiv R S (Fin r → ℤ)
  let eBialgHom : (S ⊗[R] AddMonoidAlgebra R (Fin r → ℤ)) →ₐc[S]
      AddMonoidAlgebra S (Fin r → ℤ) :=
    { eAlg.toAlgHom with
      map_smul' := fun r x => map_smul eAlg.toAlgHom r x
      counit_comp := by
        apply LinearMap.ext; intro x
        induction x using TensorProduct.inductionOn with
        | tmul s a =>
          induction a using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add a₁ a₂ h₁ h₂ =>
            rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
          | single g c =>
            have htmul : s ⊗ₜ[R] AddMonoidAlgebra.single g c =
                (s * algebraMap R S c) • ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g (1 : R)) := by
              rw [show AddMonoidAlgebra.single g c = c • AddMonoidAlgebra.single g (1 : R) by
                rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one],
                ← TensorProduct.smul_tmul,
                show c • s = (s * algebraMap R S c) • (1 : S) by
                  rw [Algebra.smul_def, smul_eq_mul, mul_one, mul_comm],
                TensorProduct.smul_tmul']
            rw [htmul, map_smul, map_smul]
            congr 1
            simp only [LinearMap.comp_apply]
            change Coalgebra.counit (R := S) (eAlg ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g 1)) = _
            rw [baseChangeAddMonoidAlgebraEquiv_tmul_single]
            simp
        | add x₁ x₂ h₁ h₂ =>
          rw [map_add, map_add, h₁, h₂]
      map_comp_comul := by
        apply LinearMap.ext; intro x
        induction x using TensorProduct.inductionOn with
        | tmul s a =>
          induction a using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add a₁ a₂ h₁ h₂ =>
            rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
          | single g c =>
            have htmul : s ⊗ₜ[R] AddMonoidAlgebra.single g c =
                (s * algebraMap R S c) • ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g (1 : R)) := by
              rw [show AddMonoidAlgebra.single g c = c • AddMonoidAlgebra.single g (1 : R) by
                rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one],
                ← TensorProduct.smul_tmul,
                show c • s = (s * algebraMap R S c) • (1 : S) by
                  rw [Algebra.smul_def, smul_eq_mul, mul_one, mul_comm],
                TensorProduct.smul_tmul']
            rw [htmul, map_smul, map_smul]
            congr 1
            simp only [LinearMap.comp_apply]
            change (TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap)
                (Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g 1)) =
              Coalgebra.comul (R := S) (eAlg ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g 1))
            have heq : eAlg ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g 1) =
                AddMonoidAlgebra.single g 1 :=
              baseChangeAddMonoidAlgebraEquiv_tmul_single R S (Fin r → ℤ) g
            rw [heq]
            simp
            rw [heq]
        | add x₁ x₂ h₁ h₂ =>
          rw [map_add, map_add, h₁, h₂] }
  let eBialgInv : AddMonoidAlgebra S (Fin r → ℤ) →ₐc[S]
      (S ⊗[R] AddMonoidAlgebra R (Fin r → ℤ)) :=
    { eAlg.symm.toAlgHom with
      map_smul' := fun r x => map_smul eAlg.symm.toAlgHom r x
      counit_comp := by
        apply LinearMap.ext; intro a
        induction a using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        | single g s =>
          rw [show AddMonoidAlgebra.single g s = s • AddMonoidAlgebra.single g (1 : S) by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]]
          rw [map_smul, map_smul]
          congr 1
          simp only [LinearMap.comp_apply]
          change Coalgebra.counit (R := S) (eAlg.symm (AddMonoidAlgebra.single g 1)) = _
          rw [baseChangeAddMonoidAlgebraEquiv_symm_single]
          simp
      map_comp_comul := by
        apply LinearMap.ext; intro a
        induction a using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        | single g s =>
          rw [show AddMonoidAlgebra.single g s = s • AddMonoidAlgebra.single g (1 : S) by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]]
          rw [map_smul, map_smul]
          congr 1
          simp only [LinearMap.comp_apply]
          change (TensorProduct.map eAlg.symm.toLinearMap eAlg.symm.toLinearMap)
              (Coalgebra.comul (R := S) (AddMonoidAlgebra.single g 1)) =
            Coalgebra.comul (R := S) (eAlg.symm (AddMonoidAlgebra.single g 1))
          have heq : eAlg.symm (AddMonoidAlgebra.single g 1) =
              (1 : S) ⊗ₜ[R] AddMonoidAlgebra.single g 1 :=
            baseChangeAddMonoidAlgebraEquiv_symm_single R S (Fin r → ℤ) g
          rw [heq]
          simp
          rw [heq] }
  let eBialg : CommBialgCat.of S (S ⊗[R] AddMonoidAlgebra R (Fin r → ℤ)) ≅
      CommBialgCat.of S (AddMonoidAlgebra S (Fin r → ℤ)) :=
    { hom := CommBialgCat.ofHom eBialgHom
      inv := CommBialgCat.ofHom eBialgInv
      hom_inv_id := by
        apply CommBialgCat.hom_ext; apply BialgHom.coe_toAlgHom_injective; apply AlgHom.ext
        intro x; exact eAlg.symm_apply_apply x
      inv_hom_id := by
        apply CommBialgCat.hom_ext; apply BialgHom.coe_toAlgHom_injective; apply AlgHom.ext
        intro x; exact eAlg.apply_symm_apply x }
  let f1 : (GroupScheme.baseChange (algebraMap R S) (GroupScheme.splitTorus R r)).X ⟶
      (Spec (.of (S ⊗[R] AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of S)) :=
    (pullbackSymmetry _ _ ≪≫ pullbackSpecIso' R S (AddMonoidAlgebra R (Fin r → ℤ))).hom.asOver
      (Spec (.of S))
  haveI : IsIso ((Over.forget (Spec (.of S))).map f1) :=
    inferInstanceAs (IsIso
      (pullbackSymmetry _ _ ≪≫ pullbackSpecIso' R S (AddMonoidAlgebra R (Fin r → ℤ))).hom)
  haveI : IsIso f1 := isIso_of_reflects_iso f1 (Over.forget _)
  let iso1 := asIso f1
  haveI hmon1 : IsMonHom iso1.hom :=
    inferInstanceAs (IsMonHom ((pullbackSymmetry _ _ ≪≫
      pullbackSpecIso' R S (AddMonoidAlgebra R (Fin r → ℤ))).hom.asOver (Spec (.of S))))
  let isoMon2 := (bialgSpec (.of S)).mapIso eBialg.symm.op
  let iso2 : (Spec (.of (S ⊗[R] AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of S)) ≅
      (GroupScheme.splitTorus S r).X :=
    (Mon.forget (Over (Spec (.of S)))).mapIso isoMon2
  haveI hmon2 : IsMonHom iso2.hom := by
    change IsMonHom isoMon2.hom.hom
    infer_instance
  haveI : IsMonHom (iso1 ≪≫ iso2).hom := inferInstanceAs (IsMonHom (iso1.hom ≫ iso2.hom))
  exact Grp.mkIso' (iso1 ≪≫ iso2)

/-- The split torus `𝔾ₘʳ` is a genuine Mathlib `SemiabelianVariety F` for every `r : ℕ`. -/
noncomputable def splitTorusSemiabelian (F : Type) [Field F] (r : ℕ) :
    SemiabelianVariety F where
  toGroupScheme := GroupScheme.splitTorus F r
  comm := inferInstanceAs (IsCommMonObj
    ((Spec (.of (AddMonoidAlgebra F (Fin r → ℤ)))).asOver (Spec (.of F))))
  locallyOfFiniteType := by
    change LocallyOfFiniteType (Spec (.of (AddMonoidAlgebra F (Fin r → ℤ))) ↘ Spec (.of F))
    infer_instance
  quasiCompact := by
    change QuasiCompact (Spec (.of (AddMonoidAlgebra F (Fin r → ℤ))) ↘ Spec (.of F))
    infer_instance
  isSeparated := by
    change IsSeparated (Spec (.of (AddMonoidAlgebra F (Fin r → ℤ))) ↘ Spec (.of F))
    infer_instance
  isSemiabelian := by
    let T := GroupScheme.splitTorus F r
    let B := zeroAbelianVariety F
    have hT : GroupScheme.IsTorus T :=
      ⟨r, ⟨baseChangeSplitTorusIso F (AlgebraicClosure F) r⟩⟩
    let BGrp : GroupScheme F := Grp.mk (𝟙_ (Over (Spec (.of F))))
    have hmon : IsMonHom (toUnit T.X : T.X ⟶ BGrp.X) :=
      { one_hom := toUnit_unique _ _
        mul_hom := toUnit_unique _ _ }
    let pGrp : T ⟶ BGrp := Grp.homMk (A := T) (B := BGrp) (toUnit T.X)
    refine ⟨T, B, 𝟙 T, pGrp, hT, ?_, ?_⟩
    · refine ⟨fun y => ⟨(MonObj.one (X := T.X)).left (IsLocalRing.closedPoint F), ?_⟩⟩
      exact Subsingleton.elim (α := (Spec (.of F) : Type)) _ _
    · have hone : MonObj.one (X := BGrp.X) = 𝟙 BGrp.X := toUnit_unique _ _
      change IsPullback (𝟙 T.X) (toUnit T.X) (toUnit T.X) (MonObj.one (X := BGrp.X))
      rw [hone]
      exact IsPullback.of_horiz_isIso ⟨toUnit_unique _ _⟩

/-- The genuine 1-dimensional multiplicative torus `𝔾ₘ` as a `SemiabelianVariety`. -/
noncomputable abbrev gmSemiabelian (F : Type) [Field F] : SemiabelianVariety F :=
  splitTorusSemiabelian F 1

/-! ## 3. Non-trivial 1-dimensional `ConstantFormalChart` & `M = ℤ_p · t` on `𝔾ₘ` over `𝔽_p[[t]]` -/

section NonTrivialGmTheoremB

variable (p : ℕ) [Fact p.Prime]

/-- The non-zero formal point `z₀ = t ∈ 𝒫(R)` of `𝔾̂ₘ` over `𝔽_p[[t]]`. -/
noncomputable def gmPointT : FormalPointsR (mulFormalGroupLaw (ZMod p)) where
  val _ := PowerSeries.X
  zero_const _ := PowerSeries.constantCoeff_X

lemma gmPointT_ne_zero : gmPointT p ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : FormalPointsR (mulFormalGroupLaw (ZMod p)) =>
    PowerSeries.coeff 1 (z.val 0)) h
  simp [gmPointT] at h0

/-- On `𝔾̂ₘ`, `1 + (n • z) = (1 + z) ^ n`! -/
lemma one_add_nsmul_gm (z : FormalPointsR (mulFormalGroupLaw (ZMod p))) (n : ℕ) :
    1 + (n • z).val 0 = (1 + z.val 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    have hadd : (n • z + z).val 0 = (n • z).val 0 + z.val 0 + (n • z).val 0 * z.val 0 := by
      have hs := FormalPointsR.hasSubst_pair (n • z) z
      have hF : (mulFormalGroupLaw (ZMod p)).F 0 =
          MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.X (Sum.inr 0) +
            MvPowerSeries.X (Sum.inl 0) * MvPowerSeries.X (Sum.inr 0) := rfl
      change MvPowerSeries.subst (Sum.elim (n • z).val z.val)
        ((mulFormalGroupLaw (ZMod p)).F 0) = _
      rw [hF, ← MvPowerSeries.substAlgHom_apply hs, map_add, map_add, map_mul,
        MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
        MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
      simp
    rw [hadd]
    linear_combination ih * (1 + z.val 0)

/-- In characteristic `p`, on `𝔾̂ₘ` over `𝔽_p`, `F(z) = z^p = p • z`! -/
theorem frobR_eq_p_nsmul_gm (z : FormalPointsR (mulFormalGroupLaw (ZMod p))) :
    FormalPointsR.frobR (mulFormalGroupLaw (ZMod p)) z = p • z := by
  apply FormalPointsR.ext
  intro i
  fin_cases i
  have : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_ringHom (PowerSeries.C (R := ZMod p)).injective p
  have h1 := one_add_nsmul_gm p z p
  have h2 : (1 + z.val 0) ^ p = 1 + z.val 0 ^ p := by
    rw [add_pow_char (R := PowerSeries (ZMod p)), one_pow]
  rw [h2] at h1
  have h3 : (p • z).val 0 = z.val 0 ^ p := add_left_cancel h1
  change z.val 0 ^ Fintype.card (ZMod p) = (p • z).val 0
  rw [ZMod.card, h3]

/-- The **non-zero, infinite**, compact, finitely generated, `F`-stable `ℤ_p`-submodule
`M = ℤ_p · ⟨t⟩ ⊆ 𝒫(R)` of `𝔾̂ₘ` over `𝔽_p[[t]]`! -/
noncomputable def gmModuleM : Submodule ℤ_[p] (FormalPointsInf (mulFormalGroupLaw (ZMod p))) :=
  Submodule.span ℤ_[p] {FormalPointsInf.ofR (gmPointT p)}

theorem gmModuleM_ne_bot : gmModuleM p ≠ ⊥ := by
  intro h
  have hmem : FormalPointsInf.ofR (gmPointT p) ∈ (⊥ : Submodule ℤ_[p] _) :=
    h ▸ Submodule.subset_span (Set.mem_singleton _)
  rw [Submodule.mem_bot] at hmem
  exact gmPointT_ne_zero p (FormalPointsInf.ofR_injective hmem)

theorem gmModuleM_infinite :
    ((gmModuleM p : Submodule ℤ_[p] _) :
      Set (FormalPointsInf (mulFormalGroupLaw (ZMod p)))).Infinite := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  let f : ℕ → FormalPointsInf (mulFormalGroupLaw (ZMod p)) :=
    fun k => ((p : ℤ_[p]) ^ k) • FormalPointsInf.ofR (gmPointT p)
  have hf_mem : ∀ k, f k ∈ gmModuleM p := fun k =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hf_val : ∀ k, FormalPointsInf.coord (f k) 0 = (PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [f, pow_zero, one_smul, pow_one, FormalPointsInf.coord_ofR]
      rfl
    | succ k ih =>
      have hstep : f (k + 1) = FormalPointsInf.frobInf (f k) := by
        change ((p : ℤ_[p]) ^ (k + 1)) • FormalPointsInf.ofR (gmPointT p) =
          FormalPointsInf.frobInf (((p : ℤ_[p]) ^ k) • FormalPointsInf.ofR (gmPointT p))
        rw [← ofR_smul, ← ofR_smul, FormalPointsInf.frobInf_ofR, frobR_smul, frobR_eq_p_nsmul_gm,
          ← Nat.cast_smul_eq_nsmul (R := ℤ_[p]) p, smul_comm, ← mul_smul, ← pow_succ']
      rw [hstep]
      have hpr : ∃ z : FormalPointsR (mulFormalGroupLaw (ZMod p)),
          FormalPointsInf.ofR z = f k :=
        ⟨((p : ℤ_[p]) ^ k) • gmPointT p, (ofR_smul _ _).symm⟩
      obtain ⟨z, hz⟩ := hpr
      rw [← hz, FormalPointsInf.frobInf_ofR, FormalPointsInf.coord_ofR]
      have hz0 : z.val 0 = PowerSeries.X ^ (p ^ k) := by
        have := ih; rw [← hz, FormalPointsInf.coord_ofR] at this; exact this
      change z.val 0 ^ Fintype.card (ZMod p) = _
      rw [ZMod.card, hz0, ← pow_mul, pow_succ]
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have hX := congrArg (fun x => PowerSeries.coeff (p ^ k₁) (FormalPointsInf.coord x 0)) heq
    rw [hf_val k₁, hf_val k₂, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow] at hX
    simp only [ite_true] at hX
    by_contra hne
    have hpow_ne : p ^ k₁ ≠ p ^ k₂ := fun hp => hne (Nat.pow_right_injective hp2 hp)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hpow_ne)] at hX
    exact one_ne_zero hX
  exact (Set.infinite_range_of_injective hf_inj).mono (by rintro _ ⟨k, rfl⟩; exact hf_mem k)

theorem gmModuleM_le_PR :
    gmModuleM p ≤ FormalPointsInf.PR (mulFormalGroupLaw (ZMod p)) := by
  rw [gmModuleM, Submodule.span_le]
  rintro _ rfl
  exact ⟨gmPointT p, rfl⟩

theorem gmModuleM_fg : (gmModuleM p).FG :=
  ⟨{FormalPointsInf.ofR (gmPointT p)}, by simp [gmModuleM]⟩

theorem gmModuleM_frob_stable :
    ∀ x ∈ gmModuleM p, FormalPointsInf.frobInf x ∈ gmModuleM p := by
  intro x hx
  rw [gmModuleM, Submodule.mem_span_singleton] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  refine ⟨(p : ℤ_[p]) * a, ?_⟩
  rw [← ofR_smul, ← ofR_smul, FormalPointsInf.frobInf_ofR, frobR_smul, frobR_eq_p_nsmul_gm,
    mul_smul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul (R := ℤ_[p]) p, smul_comm]

theorem gmModuleM_compact :
    IsCompact (FormalPointsInf.coord '' ((gmModuleM p : Submodule ℤ_[p] _) :
      Set (FormalPointsInf (mulFormalGroupLaw (ZMod p))))) := by
  have himg : FormalPointsInf.coord '' ((gmModuleM p : Submodule ℤ_[p] _) :
      Set (FormalPointsInf (mulFormalGroupLaw (ZMod p)))) =
      (fun a : ℤ_[p] => FormalPointsInf.coord (a • FormalPointsInf.ofR (gmPointT p))) '' Set.univ := by
    ext v
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [gmModuleM, Submodule.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a • FormalPointsInf.ofR (gmPointT p),
        Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _)), rfl⟩
  rw [himg]
  exact isCompact_univ.image
    (continuous_coord_smul_inf (p := p) (FormalPointsInf.ofR (gmPointT p)) ⟨gmPointT p, rfl⟩)

/-- Formal completion hom `θ : R[T, T⁻¹] →ₐ[R] R[[Z₀]]` sending `T ↦ 1 + Z₀` for `𝔾ₘ`. -/
noncomputable def gmTheta :
    AddMonoidAlgebra (PowerSeries (ZMod p)) (Fin 1 → ℤ) →ₐ[PowerSeries (ZMod p)]
      MvPowerSeries (Fin 1) (PowerSeries (ZMod p)) :=
  let u : (MvPowerSeries (Fin 1) (PowerSeries (ZMod p)))ˣ :=
    (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp : IsUnit
      (MvPowerSeries.constantCoeff (1 + MvPowerSeries.X (0 : Fin 1) :
        MvPowerSeries (Fin 1) (PowerSeries (ZMod p)))))).unit
  AddMonoidAlgebra.lift (PowerSeries (ZMod p))
    (MvPowerSeries (Fin 1) (PowerSeries (ZMod p))) (Fin 1 → ℤ)
    { toFun := fun g => ((u ^ (Multiplicative.toAdd g 0) :
        (MvPowerSeries (Fin 1) (PowerSeries (ZMod p)))ˣ) :
        MvPowerSeries (Fin 1) (PowerSeries (ZMod p)))
      map_one' := by
        rw [toAdd_one]; simp
      map_mul' := fun g₁ g₂ => by
        rw [toAdd_mul]
        change ((u ^ (Multiplicative.toAdd g₁ 0 + Multiplicative.toAdd g₂ 0) :
          (MvPowerSeries (Fin 1) (PowerSeries (ZMod p)))ˣ) :
          MvPowerSeries (Fin 1) (PowerSeries (ZMod p))) = _
        rw [zpow_add, Units.val_mul] }

/-- Helper: evaluating `gmTheta p` on `single m 1` at `x ∈ 𝒫(R_n)` gives `(1 + ιR n (levCoord n x 0)) ^ (m 0)`. -/
lemma evalFormalA_gmTheta_single (m : Fin 1 → ℤ) (x : FormalPointsInf (mulFormalGroupLaw (ZMod p)))
    (n : ℕ) (hn : (⇑FormalPointsInf.frobInf)^[n] x ∈ FormalPointsInf.PR (mulFormalGroupLaw (ZMod p))) :
    evalFormalA (p := p) (gmTheta p) x (AddMonoidAlgebra.single m 1) =
      (1 + ιR p (ZMod p) n (FormalPointsInf.levCoord n x 0)) ^ (m 0) := by
  rw [evalFormalA_eq_evalAtLevel (p := p) (gmTheta p) n x hn]
  let e1 : Fin 1 → ℤ := Pi.single (M := fun _ : Fin 1 => ℤ) 0 1
  let em1 : Fin 1 → ℤ := Pi.single (M := fun _ : Fin 1 => ℤ) 0 (-1)
  have hbase : evalAtLevel (p := p) (gmTheta p) n x hn
      (AddMonoidAlgebra.single e1 1) =
      1 + ιR p (ZMod p) n (FormalPointsInf.levCoord n x 0) := by
    have h1 : gmTheta p (AddMonoidAlgebra.single e1 1) =
        1 + MvPowerSeries.X (0 : Fin 1) := by
      unfold gmTheta
      rw [AddMonoidAlgebra.lift_single, one_smul]
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
      rw [toAdd_ofAdd]
      have he10 : e1 0 = 1 := Pi.single_eq_same (M := fun _ : Fin 1 => ℤ) 0 1
      rw [he10, zpow_one]
      exact IsUnit.unit_spec _
    have hX : packRingHom (k := ZMod p) (g := 1) (MvPowerSeries.X (0 : Fin 1)) =
        MvPowerSeries.X (1 : Fin 2) := by
      apply (MvPowerSeries.finSuccEquiv (ZMod p) 1).injective
      change (MvPowerSeries.finSuccEquiv (ZMod p) 1)
          ((MvPowerSeries.finSuccEquiv (ZMod p) 1).symm (mvToPs (MvPowerSeries.X (0 : Fin 1)))) =
        MvPowerSeries.finSuccEquiv (ZMod p) 1 (MvPowerSeries.X (1 : Fin 2))
      rw [AlgEquiv.apply_symm_apply]
      apply PowerSeries.ext; intro i; ext α
      change MvPowerSeries.coeff α (PowerSeries.coeff i (PowerSeries.mk fun d =>
          mvCoeff (MvPowerSeries.X (0 : Fin 1)) d)) = _
      rw [PowerSeries.coeff_mk, coeff_mvCoeff, MvPowerSeries.coeff_X]
      rw [MvPowerSeries.coeff_coeff_finSuccEquiv, MvPowerSeries.coeff_X]
      by_cases hi : i = 0
      · subst hi
        by_cases hα : α = Finsupp.single 0 1
        · subst hα
          have hcons : (Finsupp.single (0 : Fin 1) 1).cons 0 = Finsupp.single (1 : Fin 2) 1 := by
            apply Finsupp.ext; intro j; fin_cases j
            · simp [Finsupp.cons_zero]
            · change (Finsupp.cons 0 (Finsupp.single (0 : Fin 1) 1)) (Fin.succ 0) =
                Finsupp.single (1 : Fin 2) 1 (1 : Fin 2)
              rw [Finsupp.cons_succ]
              simp
          simp [hcons]
        · have hne : α.cons 0 ≠ Finsupp.single (1 : Fin 2) 1 := by
            intro heq
            apply hα
            apply Finsupp.ext; intro j; fin_cases j
            have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f (Fin.succ 0)) heq
            rw [Finsupp.cons_succ] at h1'
            simpa using h1'
          simp [hα, hne]
      · have hne : α.cons i ≠ Finsupp.single (1 : Fin 2) 1 := by
          intro heq
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simp [hi] at this
        by_cases hα : α = Finsupp.single 0 1
        · subst hα; simp [hi, hne, PowerSeries.coeff_one]
        · simp [hα, hne]
    have hpack1 : packRingHom (k := ZMod p) (g := 1)
        (gmTheta p (AddMonoidAlgebra.single e1 1)) =
        1 + MvPowerSeries.X (1 : Fin 2) := by
      rw [h1, map_add, map_one, hX]
    have hz : ∀ i, PowerSeries.constantCoeff (FormalPointsInf.levCoord n x i) = 0 := fun i => by
      obtain ⟨z, hz⟩ := hn
      change PowerSeries.constantCoeff (FormalPointsInf.coord ((⇑FormalPointsInf.frobInf)^[n] x) i) = 0
      rw [← hz, FormalPointsInf.coord_ofR]
      exact z.zero_const i
    have hu : PowerSeries.constantCoeff
        (PowerSeries.X ^ (Fintype.card (ZMod p) ^ n) : PowerSeries (ZMod p)) = 0 := by
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
    have hsub := FormalGroupLaw.hasSubst_ps (Chart.cons_zero hu hz)
    change ιR p (ZMod p) n (MvPowerSeries.subst
      (Fin.cons (PowerSeries.X ^ (Fintype.card (ZMod p) ^ n)) (FormalPointsInf.levCoord n x))
      (packRingHom (gmTheta p (AddMonoidAlgebra.single e1 1)))) = _
    rw [hpack1, ← MvPowerSeries.substAlgHom_apply hsub, map_add, map_one,
      MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X hsub, map_add, map_one]
    rfl
  let T1 : (AddMonoidAlgebra (PowerSeries (ZMod p)) (Fin 1 → ℤ))ˣ :=
    { val := AddMonoidAlgebra.single e1 1
      inv := AddMonoidAlgebra.single em1 1
      val_inv := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        have : e1 + em1 = 0 := by ext i; fin_cases i; simp [e1, em1]
        rw [this, ← AddMonoidAlgebra.one_def]
      inv_val := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        have : em1 + e1 = 0 := by ext i; fin_cases i; simp [e1, em1]
        rw [this, ← AddMonoidAlgebra.one_def] }
  have hm_eq : AddMonoidAlgebra.single m (1 : PowerSeries (ZMod p)) = ((T1 ^ (m 0) : _ˣ) : _) := by
    have hpow : ∀ k : ℤ, ((T1 ^ k : _ˣ) : AddMonoidAlgebra (PowerSeries (ZMod p)) (Fin 1 → ℤ)) =
        AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin 1 => ℤ) 0 k) 1 := fun k => by
      cases k with
      | ofNat n =>
        change ((T1 ^ (n : ℤ) : (AddMonoidAlgebra (PowerSeries (ZMod p)) (Fin 1 → ℤ))ˣ) :
            AddMonoidAlgebra (PowerSeries (ZMod p)) (Fin 1 → ℤ)) =
          AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin 1 => ℤ) 0 (n : ℤ))
            (1 : PowerSeries (ZMod p))
        rw [zpow_natCast]
        induction n with
        | zero =>
          rw [pow_zero, Units.val_one, Nat.cast_zero, Pi.single_zero, AddMonoidAlgebra.one_def]
        | succ n ih =>
          rw [pow_succ, Units.val_mul, ih]
          change AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin 1 => ℤ) 0 (n : ℤ)) 1 *
            AddMonoidAlgebra.single e1 1 = _
          rw [AddMonoidAlgebra.single_mul_single, one_mul]
          congr 1; ext i; fin_cases i; simp [e1]
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow]
        induction n with
        | zero =>
          simp only [pow_one, Int.negSucc_eq, Nat.cast_zero, zero_add]
          rfl
        | succ n ih =>
          rw [pow_succ, Units.val_mul, ih]
          change AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin 1 => ℤ) 0 (-((n + 1 : ℕ) : ℤ))) 1 *
            AddMonoidAlgebra.single em1 1 = _
          rw [AddMonoidAlgebra.single_mul_single, one_mul]
          congr 1; ext i; fin_cases i; simp [em1, Int.negSucc_eq]; omega
    rw [hpow (m 0)]
    congr 1; ext i; fin_cases i; simp
  rw [hm_eq]
  let fEval := (evalAtLevel (p := p) (gmTheta p) n x hn).toRingHom.toMonoidHom
  let u := Units.map fEval T1
  have hu_val : (u : LocalKbar (ZMod p)) =
      1 + ιR p (ZMod p) n (FormalPointsInf.levCoord n x 0) := hbase
  have hmap : evalAtLevel (p := p) (gmTheta p) n x hn ((T1 ^ (m 0) : _ˣ) : _) =
      ((u ^ (m 0) : _ˣ) : _) := by
    calc evalAtLevel (p := p) (gmTheta p) n x hn ((T1 ^ (m 0) : _ˣ) : _)
        = ((Units.map fEval (T1 ^ (m 0)) : _ˣ) : _) := rfl
      _ = ((u ^ (m 0) : _ˣ) : _) := by rw [map_zpow]
  rw [hmap, Units.val_zpow_eq_zpow_val, hu_val]

/-- Genuine 1-dimensional `ConstantFormalChart` on `𝔾ₘ` over `K̄ = AlgebraicClosure (𝔽_p((t)))`! -/
noncomputable def gmChart :
    ConstantFormalChart p (ZMod p) (mulFormalGroupLaw (ZMod p))
      (gmSemiabelian (LocalKbar (ZMod p))) where
  A := AddMonoidAlgebra (PowerSeries (ZMod p)) (Fin 1 → ℤ)
  θ := gmTheta p
  emb :=
    let L := LocalKbar (ZMod p)
    let eAlg := baseChangeAddMonoidAlgebraEquiv (PowerSeries (ZMod p)) L (Fin 1 → ℤ)
    let toAlgHom (x : FormalPointsInf (mulFormalGroupLaw (ZMod p))) :
        AddMonoidAlgebra L (Fin 1 → ℤ) →ₐ[L] L :=
      (evalFormal (p := p) (gmTheta p) x).comp eAlg.symm.toAlgHom
    let eUnit : 𝟙_ (Over (Spec (.of L))) ⟶ (Spec (.of L)).asOver (Spec (.of L)) :=
      Over.homMk (𝟙 (Spec (.of L))) (by
        change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap L L)) = 𝟙 _
        have hid : algebraMap L L = RingHom.id L := rfl
        rw [Category.id_comp, hid, CommRingCat.ofHom_id, Spec.map_id])
    let ePt := Spec.mapMulEquiv (R := L) (S := AddMonoidAlgebra L (Fin 1 → ℤ)) (T := L)
    let toPt (x : FormalPointsInf (mulFormalGroupLaw (ZMod p))) :
        SemiabelianVariety.RationalPoints (gmSemiabelian L) :=
      Additive.ofMul (eUnit ≫ ePt (WithConv.toConv (toAlgHom x)))
    { toFun := toPt
      map_zero' := by
        open MonObj in
        apply Additive.toMul.injective
        change eUnit ≫ ePt (WithConv.toConv (toAlgHom 0)) =
          (1 : 𝟙_ (Over (Spec (.of L))) ⟶ (gmSemiabelian L).toGroupScheme.X)
        have h0eq : WithConv.toConv (toAlgHom 0) = 1 := by
          apply WithConv.ofConv_injective
          apply AddMonoidAlgebra.algHom_ext
          · intro m
            have h0 : (⇑(FormalPointsInf.frobInf (Φ := mulFormalGroupLaw (ZMod p))))^[0] 0 ∈
                FormalPointsInf.PR (mulFormalGroupLaw (ZMod p)) := ⟨0, rfl⟩
            change evalFormal (p := p) (gmTheta p) 0 (eAlg.symm (AddMonoidAlgebra.single m 1)) =
              (Algebra.ofId L L) (Coalgebra.counit (R := L) (AddMonoidAlgebra.single m (1 : L)))
            rw [baseChangeAddMonoidAlgebraEquiv_symm_single, evalFormal_tmul, _root_.one_mul,
              evalFormalA_gmTheta_single p m 0 0 h0,
              FormalPointsInf.levCoord_zero, FormalPointsInf.coord_zero, Pi.zero_apply,
              map_zero, add_zero, one_zpow]
            simp
          · ext
        rw [h0eq, map_one]
        change eUnit ≫ (toUnit _ ≫ MonObj.one) = toUnit _ ≫ MonObj.one
        rw [← Category.assoc, toUnit_unique (eUnit ≫ toUnit _) (toUnit _)]
        rfl
      map_add' := fun x y => by
        open MonObj in
        apply Additive.toMul.injective
        change eUnit ≫ ePt (WithConv.toConv (toAlgHom (x + y))) =
          (eUnit ≫ ePt (WithConv.toConv (toAlgHom x))) *
            (eUnit ≫ ePt (WithConv.toConv (toAlgHom y)))
        have hmul_eq : WithConv.toConv (toAlgHom (x + y)) =
            WithConv.toConv (toAlgHom x) * WithConv.toConv (toAlgHom y) := by
          apply WithConv.ofConv_injective
          apply AddMonoidAlgebra.algHom_ext
          · intro m
            obtain ⟨nx, hnx⟩ := FormalPointsInf.frobInf_pow_mem_range x
            obtain ⟨ny, hny⟩ := FormalPointsInf.frobInf_pow_mem_range y
            let n := max nx ny
            have hup : ∀ (a b : ℕ) (u : FormalPointsInf (mulFormalGroupLaw (ZMod p))),
                a ≤ b → (⇑(FormalPointsInf.frobInf (Φ := mulFormalGroupLaw (ZMod p))))^[a] u ∈
                  FormalPointsInf.PR (mulFormalGroupLaw (ZMod p)) →
                (⇑(FormalPointsInf.frobInf (Φ := mulFormalGroupLaw (ZMod p))))^[b] u ∈
                  FormalPointsInf.PR (mulFormalGroupLaw (ZMod p)) := fun a b u hab ha => by
              induction b, hab using Nat.le_induction with
              | base => exact ha
              | succ j _ ih =>
                rw [Function.iterate_succ_apply']
                obtain ⟨z, hz⟩ := ih
                exact ⟨FormalPointsR.frobR _ z, by rw [← hz]; rfl⟩
            have hx := hup nx n x (le_max_left nx ny) hnx
            have hy := hup ny n y (le_max_right nx ny) hny
            have hiter : ∀ k (u v : FormalPointsInf (mulFormalGroupLaw (ZMod p))),
                (⇑FormalPointsInf.frobInf)^[k] (u + v) =
                  (⇑FormalPointsInf.frobInf)^[k] u + (⇑FormalPointsInf.frobInf)^[k] v := fun k u v => by
              induction k with
              | zero => rfl
              | succ k ih => rw [Function.iterate_succ_apply', ih, map_add,
                  Function.iterate_succ_apply', Function.iterate_succ_apply']
            have hxy : (⇑(FormalPointsInf.frobInf (Φ := mulFormalGroupLaw (ZMod p))))^[n] (x + y) ∈
                FormalPointsInf.PR (mulFormalGroupLaw (ZMod p)) := by
              rw [hiter]
              exact Submodule.add_mem _ hx hy
            have hconv : (WithConv.ofConv (WithConv.toConv (toAlgHom x) * WithConv.toConv (toAlgHom y)))
                (AddMonoidAlgebra.single m (1 : L)) =
                toAlgHom x (AddMonoidAlgebra.single m 1) * toAlgHom y (AddMonoidAlgebra.single m 1) := by
              change (LinearMap.mul' L L)
                ((TensorProduct.map (toAlgHom x).toLinearMap (toAlgHom y).toLinearMap)
                  (Coalgebra.comul (R := L) (AddMonoidAlgebra.single m 1))) = _
              rw [AddMonoidAlgebra.comul_single]
              simp
            rw [WithConv.ofConv_toConv, hconv]
            change evalFormal (p := p) (gmTheta p) (x + y) (eAlg.symm (AddMonoidAlgebra.single m 1)) =
              evalFormal (p := p) (gmTheta p) x (eAlg.symm (AddMonoidAlgebra.single m 1)) *
                evalFormal (p := p) (gmTheta p) y (eAlg.symm (AddMonoidAlgebra.single m 1))
            rw [baseChangeAddMonoidAlgebraEquiv_symm_single, evalFormal_tmul, evalFormal_tmul,
              evalFormal_tmul, _root_.one_mul, _root_.one_mul, _root_.one_mul,
              evalFormalA_gmTheta_single p m (x + y) n hxy,
              evalFormalA_gmTheta_single p m x n hx,
              evalFormalA_gmTheta_single p m y n hy, ← mul_zpow]
            congr 1
            obtain ⟨zx, hzx⟩ := hx
            obtain ⟨zy, hzy⟩ := hy
            have hadd_iter : (⇑(FormalPointsInf.frobInf (Φ := mulFormalGroupLaw (ZMod p))))^[n] (x + y) =
                FormalPointsInf.ofR (zx + zy) := by
              rw [hiter, ← hzx, ← hzy, map_add]
            have hlev_xy : FormalPointsInf.levCoord n (x + y) 0 = (zx + zy).val 0 := by
              change FormalPointsInf.coord ((⇑FormalPointsInf.frobInf)^[n] (x + y)) 0 = _
              rw [hadd_iter, FormalPointsInf.coord_ofR]
            have hlev_x : FormalPointsInf.levCoord n x 0 = zx.val 0 := by
              change FormalPointsInf.coord ((⇑FormalPointsInf.frobInf)^[n] x) 0 = _
              rw [← hzx, FormalPointsInf.coord_ofR]
            have hlev_y : FormalPointsInf.levCoord n y 0 = zy.val 0 := by
              change FormalPointsInf.coord ((⇑FormalPointsInf.frobInf)^[n] y) 0 = _
              rw [← hzy, FormalPointsInf.coord_ofR]
            rw [hlev_xy, hlev_x, hlev_y]
            have hgm : (zx + zy).val 0 = zx.val 0 + zy.val 0 + zx.val 0 * zy.val 0 := by
              have hs := FormalPointsR.hasSubst_pair zx zy
              have hF : (mulFormalGroupLaw (ZMod p)).F 0 =
                  MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.X (Sum.inr 0) +
                    MvPowerSeries.X (Sum.inl 0) * MvPowerSeries.X (Sum.inr 0) := rfl
              change MvPowerSeries.subst (Sum.elim zx.val zy.val)
                ((mulFormalGroupLaw (ZMod p)).F 0) = _
              rw [hF, ← MvPowerSeries.substAlgHom_apply hs, map_add, map_add, map_mul,
                MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
                MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
              simp
            rw [hgm, map_add, map_add, map_mul]
            ring
          · ext
        rw [hmul_eq, map_mul]
        change eUnit ≫ (CartesianMonoidalCategory.lift _ _ ≫ MonObj.mul) =
          CartesianMonoidalCategory.lift _ _ ≫ MonObj.mul
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift] }
  emb_injective := by
    intro x y hxy
    let L := LocalKbar (ZMod p)
    let eAlg := baseChangeAddMonoidAlgebraEquiv (PowerSeries (ZMod p)) L (Fin 1 → ℤ)
    have hleft : (𝟙 (Spec (.of L)) ≫
        Spec.map (CommRingCat.ofHom ((evalFormal (p := p) (gmTheta p) x).comp
          eAlg.symm.toAlgHom).toRingHom)) =
        (𝟙 (Spec (.of L)) ≫
        Spec.map (CommRingCat.ofHom ((evalFormal (p := p) (gmTheta p) y).comp
          eAlg.symm.toAlgHom).toRingHom)) :=
      congrArg (fun P => (Additive.toMul P).left) hxy
    have hSpec : Spec.map (CommRingCat.ofHom ((evalFormal (p := p) (gmTheta p) x).comp
        eAlg.symm.toAlgHom).toRingHom) =
        Spec.map (CommRingCat.ofHom ((evalFormal (p := p) (gmTheta p) y).comp
          eAlg.symm.toAlgHom).toRingHom) := by
      simpa only [Category.id_comp] using hleft
    have hRing : ((evalFormal (p := p) (gmTheta p) x).comp eAlg.symm.toAlgHom).toRingHom =
        ((evalFormal (p := p) (gmTheta p) y).comp eAlg.symm.toAlgHom).toRingHom :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec)
    have hT := congrArg (fun f => f (AddMonoidAlgebra.single (Pi.single 0 (1 : ℤ)) 1)) hRing
    obtain ⟨nx, hnx⟩ := FormalPointsInf.frobInf_pow_mem_range x
    obtain ⟨ny, hny⟩ := FormalPointsInf.frobInf_pow_mem_range y
    let n := max nx ny
    have hup : ∀ (a b : ℕ) (u : FormalPointsInf (mulFormalGroupLaw (ZMod p))),
        a ≤ b → (⇑(FormalPointsInf.frobInf (Φ := mulFormalGroupLaw (ZMod p))))^[a] u ∈
          FormalPointsInf.PR (mulFormalGroupLaw (ZMod p)) →
        (⇑(FormalPointsInf.frobInf (Φ := mulFormalGroupLaw (ZMod p))))^[b] u ∈
          FormalPointsInf.PR (mulFormalGroupLaw (ZMod p)) := fun a b u hab ha => by
      induction b, hab using Nat.le_induction with
      | base => exact ha
      | succ j _ ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨z, hz⟩ := ih
        exact ⟨FormalPointsR.frobR _ z, by rw [← hz]; rfl⟩
    have hx := hup nx n x (le_max_left nx ny) hnx
    have hy := hup ny n y (le_max_right nx ny) hny
    change evalFormal (p := p) (gmTheta p) x (eAlg.symm _) =
      evalFormal (p := p) (gmTheta p) y (eAlg.symm _) at hT
    rw [baseChangeAddMonoidAlgebraEquiv_symm_single, evalFormal_tmul, evalFormal_tmul,
      one_mul, one_mul, evalFormalA_gmTheta_single p _ x n hx,
      evalFormalA_gmTheta_single p _ y n hy] at hT
    simp only [Pi.single_eq_same, zpow_one] at hT
    have hcoord : FormalPointsInf.levCoord n x 0 = FormalPointsInf.levCoord n y 0 :=
      ιR_injective p (ZMod p) n (add_left_cancel hT)
    obtain ⟨zx, hzx⟩ := hx
    obtain ⟨zy, hzy⟩ := hy
    have hzeq : zx = zy := by
      apply FormalPointsR.ext; intro i; fin_cases i
      change zx.val 0 = zy.val 0
      have h1 : FormalPointsInf.levCoord n x 0 = zx.val 0 := by
        change FormalPointsInf.coord ((⇑FormalPointsInf.frobInf)^[n] x) 0 = _
        rw [← hzx, FormalPointsInf.coord_ofR]
      have h2 : FormalPointsInf.levCoord n y 0 = zy.val 0 := by
        change FormalPointsInf.coord ((⇑FormalPointsInf.frobInf)^[n] y) 0 = _
        rw [← hzy, FormalPointsInf.coord_ofR]
      rw [← h1, ← h2, hcoord]
    have hfn : (⇑(FormalPointsInf.frobInf (Φ := mulFormalGroupLaw (ZMod p))))^[n] x =
        (⇑(FormalPointsInf.frobInf (Φ := mulFormalGroupLaw (ZMod p))))^[n] y := by
      rw [← hzx, ← hzy, hzeq]
    exact (FormalPointsInf.frobInf.injective.iterate n) hfn
  closed_cut_out := fun X hX => by
    let eAlg := baseChangeAddMonoidAlgebraEquiv (PowerSeries (ZMod p)) (LocalKbar (ZMod p)) (Fin 1 → ℤ)
    rw [isClosed_induced_iff] at hX
    obtain ⟨S, hSc, rfl⟩ := hX
    obtain ⟨I₀, hI₀⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal S).mp hSc
    refine ⟨I₀.comap eAlg.toRingHom, fun x => ?_⟩
    rw [Set.mem_preimage, hI₀]
    change PrimeSpectrum.comap ((evalFormal (p := p) (gmTheta p) x).comp eAlg.symm.toAlgHom).toRingHom
        (IsLocalRing.closedPoint (LocalKbar (ZMod p))) ∈ PrimeSpectrum.zeroLocus (I₀ : Set _) ↔ _
    rw [PrimeSpectrum.mem_zeroLocus]
    have hbot : (IsLocalRing.closedPoint (LocalKbar (ZMod p))).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint _).isPrime.ne_top
    constructor
    · intro h f hf
      have hmem : eAlg f ∈ (PrimeSpectrum.comap
          ((evalFormal (p := p) (gmTheta p) x).comp eAlg.symm.toAlgHom).toRingHom
          (IsLocalRing.closedPoint (LocalKbar (ZMod p)))).asIdeal := h hf
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hbot, Ideal.mem_bot] at hmem
      simpa using hmem
    · intro h g hg
      rw [PrimeSpectrum.comap_asIdeal, SetLike.mem_coe, Ideal.mem_comap, hbot, Ideal.mem_bot]
      have hmem : eAlg.symm g ∈ I₀.comap eAlg.toRingHom := by
        simpa [Ideal.mem_comap] using hg
      exact h (eAlg.symm g) hmem

/-- **NON-TRIVIAL 1-DIMENSIONAL JOINT-CONSISTENCY INSTANTIATION OF `theorem_B_honest`:**
Applies `theorem_B_honest` directly to the genuine 1-dimensional multiplicative torus
`𝔾ₘ = gmSemiabelian (LocalKbar (ZMod p))`, the 1-dimensional formal group law
`𝔾̂ₘ(X, Y) = X + Y + XY`, the affine chart `R[T, T⁻¹]`, and the **non-zero, infinite**, compact,
finitely generated, `F`-stable `ℤ_p`-module `M = ℤ_p · ⟨t⟩ ⊆ 𝒫(R)`! -/
theorem sanity_theorem_B_gm :
    ∃ A : Set (FormalPointsInf (mulFormalGroupLaw (ZMod p))),
      A.Finite ∧
      A ⊆ {x | ∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ gmModuleM p} ∧
      ∃ T : FormalPointsInf (mulFormalGroupLaw (ZMod p)) →
          Set (FormalPointsInf (mulFormalGroupLaw (ZMod p))),
        (∀ a ∈ A, T a ⊆ {x | ∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ gmModuleM p} ∧
          FormalPointsInf.frobInf '' T a = T a) ∧
        {x | (∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ gmModuleM p) ∧
          (gmChart p).emb x ∈ (Set.univ : Set _)} =
          ⋃ a ∈ A, (a + ·) '' T a :=
  theorem_B_honest (gmChart p) (gmModuleM p) (gmModuleM_le_PR p) (gmModuleM_fg p)
    (gmModuleM_frob_stable p) Set.univ isClosed_univ

/-- **PROPER CLOSED SUBVARIETY INSTANTIATION OF `theorem_B_honest`:**
Instantiates `theorem_B_honest` on the genuine proper Zariski-closed subvariety
`X = {(gmChart p).emb (FormalPointsInf.ofR (gmPointT p))}` (the point `1 + t ∈ 𝔾ₘ(K̄)`, closed by
`T1Space` on `RationalPoints`), testing a nontrivial proper intersection with the infinite
`ℤ_p`-module `M = ℤ_p · ⟨t⟩`. -/
theorem sanity_theorem_B_gm_proper :
    let pt := (gmChart p).emb (FormalPointsInf.ofR (gmPointT p))
    ∃ A : Set (FormalPointsInf (mulFormalGroupLaw (ZMod p))),
      A.Finite ∧
      A ⊆ {x | ∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ gmModuleM p} ∧
      ∃ T : FormalPointsInf (mulFormalGroupLaw (ZMod p)) →
          Set (FormalPointsInf (mulFormalGroupLaw (ZMod p))),
        (∀ a ∈ A, T a ⊆ {x | ∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ gmModuleM p} ∧
          FormalPointsInf.frobInf '' T a = T a) ∧
        {x | (∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ gmModuleM p) ∧
          (gmChart p).emb x ∈ ({pt} : Set _)} =
          ⋃ a ∈ A, (a + ·) '' T a :=
  theorem_B_honest (gmChart p) (gmModuleM p) (gmModuleM_le_PR p) (gmModuleM_fg p)
    (gmModuleM_frob_stable p) _ isClosed_singleton

end NonTrivialGmTheoremB

end OrdinaryML.Honest.Sanity

#print axioms OrdinaryML.Honest.theorem_B_honest
#print axioms OrdinaryML.Honest.theorem_A_honest
#print axioms OrdinaryML.Honest.Sanity.sanity_theorem_B_gm
#print axioms OrdinaryML.Honest.Sanity.sanity_theorem_B_gm_proper
