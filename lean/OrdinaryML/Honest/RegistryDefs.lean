-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- `AbelianVariety`, `GroupScheme`, `splitTorus`, `IsTorus`, `IsSemiabelian` adapted from
-- `lsernau/abc-lean` (Apache 2.0); `FormalGroupLaw`, `assocLeftFam`, `assocRightFam`, and
-- `hasSubst_*` adapted from Michael Stoll's `ChabautyColeman.FormalGroupLaw` (Apache 2.0).
module

public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Finiteness.Basic
import OrdinaryML.Defs
import OrdinaryML.Proofs.Series
import OrdinaryML.Proofs.ChartSeries

/-!
# Consolidated Definitions for Theorem B (`OrdinaryML.Honest.theorem_B_honest`)

Single-module definition file holding every definition, structure, and instance appearing in the
type of `OrdinaryML.Honest.theorem_B_honest`, together with the named definition-support lemmas
proving their group, Frobenius, `ℤ_p`-module, and formal-evaluation laws. `RegistryChallenge.lean`
mirrors these exact definitions in the same order using Mathlib-only imports.
-/

@[expose] public section

namespace OrdinaryML.Honest

/-! ## 1. Group schemes, tori, abelian varieties, and semiabelian varieties -/

section Schemes

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
open Topology

/-- A group scheme over a commutative ring `R`: a group object in `Over (Spec (.of R))`.
(Adapted from `abc_lean` `GroupScheme`, Apache 2.0.) -/
abbrev GroupScheme (R : Type) [CommRing R] : Type 1 :=
  Grp (Over (Spec (.of R)))

namespace GroupScheme

/-- Base change of a group scheme along a ring homomorphism `e : R →+* S`. -/
noncomputable abbrev baseChange {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : GroupScheme R) : GroupScheme S :=
  (Over.pullback (Spec.map (CommRingCat.ofHom e))).mapGrp.obj G

/-- The split torus `𝔾ₘʳ` over `R`, spectrum of the group algebra `R[ℤʳ]`. -/
noncomputable def splitTorus (R : Type) [CommRing R] (r : ℕ) : GroupScheme R :=
  .mk ((Spec (.of (AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of R)))

/-- A torus over a field `k`: a group scheme becoming isomorphic to `𝔾ₘʳ` over `k̄`. -/
def IsTorus {k : Type} [Field k] (T : GroupScheme k) : Prop :=
  ∃ r : ℕ, Nonempty (baseChange (algebraMap k (AlgebraicClosure k)) T ≅ splitTorus _ r)

end GroupScheme

/-- An abelian variety over a field `F`: a proper, geometrically integral group scheme over `F`.
(Adapted from `abc_lean` `AbelianVariety`, Apache 2.0.) -/
structure AbelianVariety (F : Type) [Field F] : Type 1 where
  toOver : Over (Spec (.of F))
  grp : GrpObj toOver
  proper : IsProper toOver.hom
  integral : GeometricallyIntegral toOver.hom

attribute [instance] AbelianVariety.grp AbelianVariety.proper AbelianVariety.integral

namespace GroupScheme

/-- A group scheme `G` over `k` is semiabelian: it maps surjectively onto an abelian variety `B`
with scheme-theoretic kernel a torus `T` (adapted from `abc_lean`, Apache 2.0). -/
def IsSemiabelian {k : Type} [Field k] (G : GroupScheme k) : Prop :=
  ∃ (T : GroupScheme k) (B : AbelianVariety k) (i : T ⟶ G) (π : G ⟶ .mk B.toOver),
    IsTorus T ∧ Surjective π.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) π.hom.hom η

end GroupScheme

/-- A semiabelian variety over a field `F`: a commutative, locally-of-finite-type, quasi-compact,
separated group scheme over `F` that is an extension of an abelian variety by a torus. -/
structure SemiabelianVariety (F : Type) [Field F] : Type 1 where
  toGroupScheme : GroupScheme F
  comm : IsCommMonObj toGroupScheme.X
  locallyOfFiniteType : LocallyOfFiniteType toGroupScheme.X.hom
  quasiCompact : QuasiCompact toGroupScheme.X.hom
  isSeparated : IsSeparated toGroupScheme.X.hom
  isSemiabelian : GroupScheme.IsSemiabelian toGroupScheme

attribute [instance] SemiabelianVariety.comm SemiabelianVariety.locallyOfFiniteType
  SemiabelianVariety.quasiCompact SemiabelianVariety.isSeparated

namespace SemiabelianVariety

variable {F : Type} [Field F]

/-- The additive commutative group `G(F)` of `F`-rational points of `G`, i.e., sections
`Spec F ⟶ G` over `Spec F`. -/
def RationalPoints (G : SemiabelianVariety F) : Type :=
  Additive (𝟙_ (Over (Spec (.of F))) ⟶ G.toGroupScheme.X)

noncomputable instance (G : SemiabelianVariety F) : AddCommGroup (RationalPoints G) :=
  inferInstanceAs (AddCommGroup (Additive (𝟙_ (Over (Spec (.of F))) ⟶ G.toGroupScheme.X)))

/-- Canonical map sending an `F`-point `P : Spec F ⟶ G` to the image of the unique point
of `Spec F` inside the underlying topological space of the scheme `G`. -/
noncomputable def pointToScheme {G : SemiabelianVariety F} (P : RationalPoints G) :
    G.toGroupScheme.X.left :=
  (Additive.toMul P).left (IsLocalRing.closedPoint F)

/-- Honest Zariski subspace topology on `G(F)`, induced by `pointToScheme : G(F) → G`. -/
noncomputable instance instTopologicalSpace (G : SemiabelianVariety F) :
    TopologicalSpace (RationalPoints G) :=
  TopologicalSpace.induced (pointToScheme (G := G)) inferInstance

end SemiabelianVariety

end Schemes

/-! ## 2. Multidimensional commutative formal group laws and formal points -/

section FormalGroupSection

open MvPowerSeries
open scoped PowerSeries.WithPiTopology TensorProduct

section Families

variable {O : Type*} [CommRing O] {ι : Type*}

/-- Substitution family embedding `F(X, Y)` into the first two of three blocks of variables. -/
noncomputable def assocLeftFam (F : ι → MvPowerSeries (ι ⊕ ι) O) :
    ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O :=
  Sum.elim
    (fun j => MvPowerSeries.subst
      (Sum.elim (fun a => MvPowerSeries.X (Sum.inl a))
        (fun b => MvPowerSeries.X (Sum.inr (Sum.inl b)))) (F j))
    (fun j => MvPowerSeries.X (Sum.inr (Sum.inr j)))

/-- Substitution family embedding `F(Y, Z)` into the last two of three blocks of variables. -/
noncomputable def assocRightFam (F : ι → MvPowerSeries (ι ⊕ ι) O) :
    ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O :=
  Sum.elim
    (fun j => MvPowerSeries.X (Sum.inl j))
    (fun j => MvPowerSeries.subst
      (Sum.elim (fun a => MvPowerSeries.X (Sum.inr (Sum.inl a)))
        (fun b => MvPowerSeries.X (Sum.inr (Sum.inr b)))) (F j))

end Families

/-- An `ι`-dimensional commutative formal group law over `O`: a family of power series `F i`
in two blocks of `ι` variables (`ι ⊕ ι`), satisfying `F(X, 0) = X`, `F(0, Y) = Y`,
`F(X, Y) = F(Y, X)`, and `F(F(X, Y), Z) = F(X, F(Y, Z))`.
(Adapted from `ChabautyColeman.FormalGroupLaw`, Apache 2.0.) -/
structure FormalGroupLaw (O : Type*) [CommRing O] (ι : Type*) where
  F : ι → MvPowerSeries (ι ⊕ ι) O
  zero_constantCoeff : ∀ i, MvPowerSeries.constantCoeff (F i) = 0
  add_zero' : ∀ i, MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X (fun _ => 0) : ι ⊕ ι → MvPowerSeries ι O) (F i) =
    MvPowerSeries.X i
  zero_add' : ∀ i, MvPowerSeries.subst
    (Sum.elim (fun _ => 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) (F i) =
    MvPowerSeries.X i
  comm' : ∀ i, MvPowerSeries.subst (fun s => MvPowerSeries.X s.swap) (F i) = F i
  assoc' : ∀ i, MvPowerSeries.subst (assocLeftFam F) (F i) =
    MvPowerSeries.subst (assocRightFam F) (F i)

namespace FormalGroupLaw

variable {O : Type*} [CommRing O] {ι : Type*} [Finite ι]

lemma hasSubst_unitR :
    MvPowerSeries.HasSubst
      (Sum.elim MvPowerSeries.X (fun _ => 0) : ι ⊕ ι → MvPowerSeries ι O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_unitL :
    MvPowerSeries.HasSubst
      (Sum.elim (fun _ => 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_swap :
    MvPowerSeries.HasSubst
      (fun s : ι ⊕ ι => (MvPowerSeries.X s.swap : MvPowerSeries (ι ⊕ ι) O)) :=
  hasSubst_of_constantCoeff_zero (fun _ => by simp)

lemma hasSubst_emb12 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι => MvPowerSeries.X (Sum.inl a))
        (fun b : ι => MvPowerSeries.X (Sum.inr (Sum.inl b))) :
        ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_emb23 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι => MvPowerSeries.X (Sum.inr (Sum.inl a)))
        (fun b : ι => MvPowerSeries.X (Sum.inr (Sum.inr b))) :
        ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_assocLeft (Φ : FormalGroupLaw O ι) :
    MvPowerSeries.HasSubst (assocLeftFam Φ.F) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · exact constantCoeff_subst_eq_zero (hasSubst_emb12 (O := O) (ι := ι))
      (by rintro (a | b) <;> simp) (Φ.zero_constantCoeff j)
  · exact MvPowerSeries.constantCoeff_X _

lemma hasSubst_assocRight (Φ : FormalGroupLaw O ι) :
    MvPowerSeries.HasSubst (assocRightFam Φ.F) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · exact MvPowerSeries.constantCoeff_X _
  · exact constantCoeff_subst_eq_zero (hasSubst_emb23 (O := O) (ι := ι))
      (by rintro (a | b) <;> simp) (Φ.zero_constantCoeff j)

/-- Substituting a tuple `a : σ → PowerSeries O` with zero constant term satisfies `HasSubst`. -/
lemma hasSubst_ps {σ : Type*} [Finite σ] {a : σ → PowerSeries O}
    (ha : ∀ s, PowerSeries.constantCoeff (a s) = 0) :
    MvPowerSeries.HasSubst a :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => ha s

private lemma eq_zero_of_degree_eq_zero {σ : Type*} {d : σ →₀ ℕ} (h : d.degree = 0) : d = 0 := by
  ext s
  have hle : d s ≤ d.degree := by
    rw [Finsupp.degree]
    by_cases hs : s ∈ d.support
    · exact Finset.single_le_sum (f := fun x => d x) (fun _ _ => Nat.zero_le _) hs
    · rw [Finsupp.notMem_support_iff.mp hs]; exact Nat.zero_le _
  change d s = 0
  omega

private lemma exists_single_of_degree_eq_one {σ : Type*} {d : σ →₀ ℕ} (h : d.degree = 1) :
    ∃ s : σ, d = Finsupp.single s 1 := by
  classical
  have hne : d ≠ 0 := fun h0 => by simp [h0] at h
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hspos : 1 ≤ d s := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
  have hsum : d s + ∑ t ∈ d.support.erase s, d t = 1 := by
    simpa [Finsupp.degree, Finsupp.sum] using (Finset.add_sum_erase d.support (fun x => d x) hs).trans h
  have hds : d s = 1 := by omega
  have hrest : ∑ t ∈ d.support.erase s, d t = 0 := by omega
  refine ⟨s, ?_⟩
  ext t
  by_cases hts : t = s
  · subst hts; simp [hds]
  · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h.symm hts)]
    by_cases ht : t ∈ d.support
    · exact (Finset.sum_eq_zero_iff.mp hrest) t (Finset.mem_erase.mpr ⟨hts, ht⟩)
    · exact Finsupp.notMem_support_iff.mp ht

theorem coeff_single_inl [DecidableEq ι] (Φ : FormalGroupLaw O ι) (i j : ι) :
    MvPowerSeries.coeff (Finsupp.single (Sum.inl j) 1) (Φ.F i) = if i = j then 1 else 0 := by
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single j 1)) (Φ.add_zero' i)
  rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_subst (hasSubst_unitR (O := O) (ι := ι))] at h
  rw [finsum_eq_single _ (Finsupp.single (Sum.inl j) 1)] at h
  · rw [Finsupp.prod_single_index (by simp), pow_one, Sum.elim_inl, MvPowerSeries.coeff_X] at h
    simp only [↓reduceIte, smul_eq_mul, mul_one] at h
    have hif : (if Finsupp.single j 1 = Finsupp.single i 1 then (1 : O) else 0) =
        if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := fun he => by
          have := congrArg (fun f : ι →₀ ℕ => f j) he
          simp [Ne.symm hij] at this
        simp [hij, hne]
    rw [hif] at h
    exact h
  · intro d hd
    by_cases h1 : ∀ s : ι, d (Sum.inr s) = 0
    · have hprod : (d.prod fun s e =>
          (Sum.elim MvPowerSeries.X (fun _ => (0 : MvPowerSeries ι O)) s) ^ e) =
          MvPowerSeries.monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) 1 := by
        classical
        have hsupp : ∀ s ∈ d.support, ∃ a, s = Sum.inl a := by
          intro s hs
          cases s with
          | inl a => exact ⟨a, rfl⟩
          | inr b => exact absurd (h1 b) (Finsupp.mem_support_iff.mp hs)
        rw [Finsupp.prod]
        have hcomap : (d.comapDomain Sum.inl Sum.inl_injective.injOn).support.image Sum.inl =
            d.support := by
          ext s
          simp only [Finset.mem_image, Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hs
            obtain ⟨a, rfl⟩ := hsupp s (Finsupp.mem_support_iff.mpr hs)
            exact ⟨a, hs, rfl⟩
        have hprod1 : (∏ a ∈ d.support,
            Sum.elim (MvPowerSeries.X (R := O)) (fun _ => 0) a ^ d a) =
            ∏ a ∈ (d.comapDomain Sum.inl Sum.inl_injective.injOn).support,
              (MvPowerSeries.X a : MvPowerSeries ι O) ^ d (Sum.inl a) := by
          conv_lhs => rw [← hcomap]
          rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl_injective h)]
          simp only [Sum.elim_inl]
        rw [hprod1]
        have hmono : ∀ (s : Finset ι) (f : ι → ℕ),
            (∏ a ∈ s, (MvPowerSeries.X a : MvPowerSeries ι O) ^ f a) =
            MvPowerSeries.monomial (∑ a ∈ s, Finsupp.single a (f a)) 1 := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp [MvPowerSeries.monomial_zero_eq_C]
          | @insert a s has ih =>
            rw [Finset.prod_insert has, Finset.sum_insert has, ih]
            rw [show (MvPowerSeries.X a : MvPowerSeries ι O) ^ f a =
                MvPowerSeries.monomial (Finsupp.single a (f a)) 1 by
              rw [MvPowerSeries.X, MvPowerSeries.monomial_pow, one_pow, Finsupp.smul_single,
                smul_eq_mul, mul_one]]
            rw [MvPowerSeries.monomial_mul_monomial, mul_one]
        rw [hmono]
        apply congrArg (fun m => MvPowerSeries.monomial m (1 : O))
        ext a
        rw [Finsupp.finsetSum_apply, Finsupp.comapDomain_apply]
        by_cases ha : d (Sum.inl a) = 0
        · rw [ha]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hba : b = a
          · subst hba; simp [ha]
          · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hba)]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba
            rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hba)]
          · intro hmem; exact absurd (Finsupp.mem_support_iff.mpr (by simpa using ha)) hmem
      rw [hprod, MvPowerSeries.coeff_monomial]
      split_ifs with heq
      · exfalso
        apply hd
        ext s
        cases s with
        | inl a =>
          have := congrArg (fun f : ι →₀ ℕ => f a) heq
          simpa [Finsupp.comapDomain_apply, Finsupp.single_apply] using this.symm
        | inr b => simp [h1 b]
      · simp
    · push Not at h1
      obtain ⟨b, hb⟩ := h1
      have h0 : (d.prod fun s e =>
          (Sum.elim MvPowerSeries.X (fun _ => (0 : MvPowerSeries ι O)) s) ^ e) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hb) (by simp [zero_pow hb])
      rw [h0, map_zero, smul_zero]

theorem coeff_single_inr [DecidableEq ι] (Φ : FormalGroupLaw O ι) (i j : ι) :
    MvPowerSeries.coeff (Finsupp.single (Sum.inr j) 1) (Φ.F i) = if i = j then 1 else 0 := by
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single (Sum.inl j) 1)) (Φ.comm' i)
  rw [Φ.coeff_single_inl i j] at h
  rw [MvPowerSeries.coeff_subst (hasSubst_swap (O := O) (ι := ι))] at h
  rw [finsum_eq_single _ (Finsupp.single (Sum.inr j) 1)] at h
  · rw [Finsupp.prod_single_index (by simp), pow_one, Sum.swap_inr, MvPowerSeries.coeff_X] at h
    simp only [↓reduceIte, smul_eq_mul, mul_one] at h
    exact h
  · intro d hd
    have hprod : (d.prod fun s e => (MvPowerSeries.X s.swap : MvPowerSeries (ι ⊕ ι) O) ^ e) =
        MvPowerSeries.monomial (d.mapDomain Sum.swap) 1 := by
      classical
      rw [Finsupp.prod]
      have hmono : ∀ (s : Finset (ι ⊕ ι)) (f : ι ⊕ ι → ℕ),
          (∏ a ∈ s, (MvPowerSeries.X a.swap : MvPowerSeries (ι ⊕ ι) O) ^ f a) =
          MvPowerSeries.monomial (∑ a ∈ s, Finsupp.single a.swap (f a)) 1 := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [MvPowerSeries.monomial_zero_eq_C]
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.sum_insert has, ih]
          rw [show (MvPowerSeries.X a.swap : MvPowerSeries (ι ⊕ ι) O) ^ f a =
              MvPowerSeries.monomial (Finsupp.single a.swap (f a)) 1 by
            rw [MvPowerSeries.X, MvPowerSeries.monomial_pow, one_pow, Finsupp.smul_single,
              smul_eq_mul, mul_one]]
          rw [MvPowerSeries.monomial_mul_monomial, mul_one]
      rw [hmono]
      exact congrArg (fun m => MvPowerSeries.monomial m (1 : O)) rfl
    rw [hprod, MvPowerSeries.coeff_monomial]
    split_ifs with heq
    · exfalso
      apply hd
      have hinv : (d.mapDomain Sum.swap).mapDomain Sum.swap = d := by
        rw [← Finsupp.mapDomain_comp]
        have : Sum.swap ∘ Sum.swap = (id : ι ⊕ ι → ι ⊕ ι) := by ext s; cases s <;> rfl
        rw [this, Finsupp.mapDomain_id]
      rw [← hinv, ← heq, Finsupp.mapDomain_single]
      rfl
    · simp

lemma coeff_pow_congr_lt {a b : PowerSeries O} {n : ℕ}
    (h : ∀ m < n, PowerSeries.coeff m a = PowerSeries.coeff m b) :
    ∀ (e : ℕ) {m : ℕ}, m < n → PowerSeries.coeff m (a ^ e) = PowerSeries.coeff m (b ^ e)
  | 0, _, _ => rfl
  | e + 1, m, hm => by
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_pow_congr_lt h e (by omega), h p.2 (by omega)]

lemma coeff_pow_eq_zero_of_lt {a : PowerSeries O} (ha : PowerSeries.constantCoeff a = 0) :
    ∀ (e m : ℕ), m < e → PowerSeries.coeff m (a ^ e) = 0
  | 0, _, hm => by omega
  | e + 1, m, hm => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, ha, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt ha e p.1 (by omega), zero_mul]

lemma coeff_finsuppProd_eq_zero_of_lt {σ : Type*} [DecidableEq σ] {a : σ → PowerSeries O}
    (ha : ∀ s, PowerSeries.constantCoeff (a s) = 0) (d : σ →₀ ℕ) :
    ∀ {m : ℕ}, m < d.degree →
      PowerSeries.coeff m (d.prod fun s e => a s ^ e) = 0 := by
  induction d using Finsupp.induction with
  | zero => intro m hm; simp at hm
  | single_add s e d hsd he ih =>
    intro m hm
    rw [Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), PowerSeries.coeff_mul]
    have hdeg : (Finsupp.single s e + d).degree = e + d.degree := by
      rw [map_add, Finsupp.degree_single]
    rw [hdeg] at hm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : p.1 < e
    · rw [coeff_pow_eq_zero_of_lt (ha s) e p.1 h1, zero_mul]
    · rw [ih (by omega), mul_zero]

lemma coeff_finsuppProd_congr_of_degree_ge_two {σ : Type*} [DecidableEq σ]
    {a b : σ → PowerSeries O}
    (ha : ∀ s, PowerSeries.constantCoeff (a s) = 0)
    (hb : ∀ s, PowerSeries.constantCoeff (b s) = 0) {n : ℕ}
    (h : ∀ s, ∀ m < n, PowerSeries.coeff m (a s) = PowerSeries.coeff m (b s))
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) :
    PowerSeries.coeff n (d.prod fun s e => a s ^ e) =
      PowerSeries.coeff n (d.prod fun s e => b s ^ e) := by
  have hlt : ∀ (d' : σ →₀ ℕ) {m : ℕ}, m < n →
      PowerSeries.coeff m (d'.prod fun s e => a s ^ e) =
        PowerSeries.coeff m (d'.prod fun s e => b s ^ e) := by
    intro d'
    induction d' using Finsupp.induction with
    | zero => intro _ _; rfl
    | single_add s e d'' _ _ ih =>
      intro m hm
      rw [Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (by simp),
        Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (by simp),
        PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [coeff_pow_congr_lt (h s) e (by omega), ih (by omega)]
  have hpow2 : ∀ (s : σ) (e : ℕ), 2 ≤ e →
      PowerSeries.coeff n (a s ^ e) = PowerSeries.coeff n (b s ^ e) := by
    intro s e he
    cases e with
    | zero => omega
    | succ e' =>
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, coeff_pow_eq_zero_of_lt (ha s) e' 0 (by omega),
            coeff_pow_eq_zero_of_lt (hb s) e' 0 (by omega), zero_mul, zero_mul]
      · by_cases hp2 : p.2 = 0
        · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, ha s, hb s, mul_zero, mul_zero]
        · rw [coeff_pow_congr_lt (h s) e' (by omega), h s p.2 (by omega)]
  induction d using Finsupp.induction with
  | zero => simp at hd
  | single_add s e d' hsd he ih =>
    rw [Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp),
      Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp),
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    have hdeg : (Finsupp.single s e + d').degree = e + d'.degree := by
      rw [map_add, Finsupp.degree_single]
    rw [hdeg] at hd
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, coeff_pow_eq_zero_of_lt (ha s) e 0 (Nat.pos_of_ne_zero he),
          coeff_pow_eq_zero_of_lt (hb s) e 0 (Nat.pos_of_ne_zero he), zero_mul, zero_mul]
    · by_cases hp2 : p.2 = 0
      · by_cases hd' : d'.degree = 0
        · have he2 : 2 ≤ e := by omega
          have hd'0 : d' = 0 := eq_zero_of_degree_eq_zero hd'
          subst hd'0
          simp only [Finsupp.prod_zero_index, PowerSeries.coeff_one, hp2, ite_true, mul_one]
          have hp1n : p.1 = n := by omega
          rw [hp1n]
          exact hpow2 s e he2
        · rw [hp2, coeff_finsuppProd_eq_zero_of_lt ha d' (Nat.pos_of_ne_zero hd'),
              coeff_finsuppProd_eq_zero_of_lt hb d' (Nat.pos_of_ne_zero hd'), mul_zero, mul_zero]
      · rw [coeff_pow_congr_lt (h s) e (by omega), hlt d' (by omega)]

theorem coeff_subst_F_congr [DecidableEq ι] (Φ : FormalGroupLaw O ι)
    {x y y' : ι → PowerSeries O}
    (hx : ∀ s, PowerSeries.constantCoeff (x s) = 0)
    (hy : ∀ s, PowerSeries.constantCoeff (y s) = 0)
    (hy' : ∀ s, PowerSeries.constantCoeff (y' s) = 0) {n : ℕ}
    (heq : ∀ s, ∀ m < n, PowerSeries.coeff m (y s) = PowerSeries.coeff m (y' s)) (i : ι) :
    PowerSeries.coeff n (MvPowerSeries.subst (Sum.elim x y) (Φ.F i)) - PowerSeries.coeff n (y i) =
      PowerSeries.coeff n (MvPowerSeries.subst (Sum.elim x y') (Φ.F i)) -
        PowerSeries.coeff n (y' i) := by
  have hxy : MvPowerSeries.HasSubst (Sum.elim x y) :=
    hasSubst_ps (by rintro (s | s); exact hx s; exact hy s)
  have hxy' : MvPowerSeries.HasSubst (Sum.elim x y') :=
    hasSubst_ps (by rintro (s | s); exact hx s; exact hy' s)
  have hsub1 : PowerSeries.coeff n (MvPowerSeries.subst (Sum.elim x y) (Φ.F i)) =
      ∑ᶠ d : ι ⊕ ι →₀ ℕ, MvPowerSeries.coeff d (Φ.F i) *
        PowerSeries.coeff n (d.prod fun s e => Sum.elim x y s ^ e) := by
    simpa [PowerSeries.coeff, smul_eq_mul] using
      MvPowerSeries.coeff_subst hxy (Φ.F i) (Finsupp.single () n)
  have hsub2 : PowerSeries.coeff n (MvPowerSeries.subst (Sum.elim x y') (Φ.F i)) =
      ∑ᶠ d : ι ⊕ ι →₀ ℕ, MvPowerSeries.coeff d (Φ.F i) *
        PowerSeries.coeff n (d.prod fun s e => Sum.elim x y' s ^ e) := by
    simpa [PowerSeries.coeff, smul_eq_mul] using
      MvPowerSeries.coeff_subst hxy' (Φ.F i) (Finsupp.single () n)
  rw [hsub1, hsub2]
  have hfin1 : (Function.support fun d : ι ⊕ ι →₀ ℕ =>
      MvPowerSeries.coeff d (Φ.F i) *
        PowerSeries.coeff n (d.prod fun s e => Sum.elim x y s ^ e)).Finite := by
    refine (MvPowerSeries.coeff_subst_finite hxy (Φ.F i) (Finsupp.single () n)).subset ?_
    intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd ⊢
    exact hd
  have hfin2 : (Function.support fun d : ι ⊕ ι →₀ ℕ =>
      MvPowerSeries.coeff d (Φ.F i) *
        PowerSeries.coeff n (d.prod fun s e => Sum.elim x y' s ^ e)).Finite := by
    refine (MvPowerSeries.coeff_subst_finite hxy' (Φ.F i) (Finsupp.single () n)).subset ?_
    intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd ⊢
    exact hd
  let S : Finset (ι ⊕ ι →₀ ℕ) :=
    (hfin1.union hfin2).toFinset ∪ {Finsupp.single (Sum.inr i) 1}
  have hs1 : (∑ᶠ d, MvPowerSeries.coeff d (Φ.F i) *
      PowerSeries.coeff n (d.prod fun s e => Sum.elim x y s ^ e)) =
      ∑ d ∈ S, MvPowerSeries.coeff d (Φ.F i) *
        PowerSeries.coeff n (d.prod fun s e => Sum.elim x y s ^ e) := by
    rw [finsum_eq_sum_of_support_subset]
    intro d hd
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ ((hfin1.union hfin2).mem_toFinset.mpr (Or.inl hd)))
  have hs2 : (∑ᶠ d, MvPowerSeries.coeff d (Φ.F i) *
      PowerSeries.coeff n (d.prod fun s e => Sum.elim x y' s ^ e)) =
      ∑ d ∈ S, MvPowerSeries.coeff d (Φ.F i) *
        PowerSeries.coeff n (d.prod fun s e => Sum.elim x y' s ^ e) := by
    rw [finsum_eq_sum_of_support_subset]
    intro d hd
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ ((hfin1.union hfin2).mem_toFinset.mpr (Or.inr hd)))
  rw [hs1, hs2]
  have hmem : Finsupp.single (Sum.inr i) 1 ∈ S :=
    Finset.mem_union_right _ (Finset.mem_singleton_self _)
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hterm1 : MvPowerSeries.coeff (Finsupp.single (Sum.inr i) 1) (Φ.F i) *
      PowerSeries.coeff n ((Finsupp.single (Sum.inr i) 1).prod fun s e => Sum.elim x y s ^ e) =
      PowerSeries.coeff n (y i) := by
    rw [Φ.coeff_single_inr i i, Finsupp.prod_single_index (by simp), pow_one, Sum.elim_inr]
    simp
  have hterm2 : MvPowerSeries.coeff (Finsupp.single (Sum.inr i) 1) (Φ.F i) *
      PowerSeries.coeff n ((Finsupp.single (Sum.inr i) 1).prod fun s e => Sum.elim x y' s ^ e) =
      PowerSeries.coeff n (y' i) := by
    rw [Φ.coeff_single_inr i i, Finsupp.prod_single_index (by simp), pow_one, Sum.elim_inr]
    simp
  rw [hterm1, hterm2, add_sub_cancel_left, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdne : d ≠ Finsupp.single (Sum.inr i) 1 := (Finset.mem_erase.mp hd).1
  by_cases hdeg0 : d.degree = 0
  · have hd0 : d = 0 := eq_zero_of_degree_eq_zero hdeg0
    subst hd0
    have h0 : MvPowerSeries.coeff 0 (Φ.F i) = 0 := Φ.zero_constantCoeff i
    rw [h0, zero_mul, zero_mul]
  · by_cases hdeg1 : d.degree = 1
    · obtain ⟨s, rfl⟩ := exists_single_of_degree_eq_one hdeg1
      cases s with
      | inl j => rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
          Sum.elim_inl, Sum.elim_inl]
      | inr j =>
        have hij : i ≠ j := fun h => hdne (by subst h; rfl)
        rw [Φ.coeff_single_inr i j, ite_eq_right_iff.mpr (fun h => absurd h hij), zero_mul, zero_mul]
    · have hdeg2 : 2 ≤ d.degree := by omega
      congr 1
      exact coeff_finsuppProd_congr_of_degree_ge_two
        (by rintro (s | s); exact hx s; exact hy s)
        (by rintro (s | s); exact hx s; exact hy' s)
        (by rintro (s | s) m hm; rfl; exact heq s m hm) d hdeg2

theorem coeff_subst_F_of_vanish_lt [DecidableEq ι] (Φ : FormalGroupLaw O ι)
    {x y : ι → PowerSeries O}
    (hx : ∀ s, PowerSeries.constantCoeff (x s) = 0)
    (hy : ∀ s, PowerSeries.constantCoeff (y s) = 0) {n : ℕ}
    (hxn : ∀ s, ∀ m < n, PowerSeries.coeff m (x s) = 0)
    (hyn : ∀ s, ∀ m < n, PowerSeries.coeff m (y s) = 0) (i : ι) :
    PowerSeries.coeff n (MvPowerSeries.subst (Sum.elim x y) (Φ.F i)) =
      PowerSeries.coeff n (x i) + PowerSeries.coeff n (y i) := by
  have _ := hxn
  have h1 := Φ.coeff_subst_F_congr hx hy (fun _ => map_zero _) (n := n)
    (fun s m hm => by rw [hyn s m hm, map_zero]) i
  rw [map_zero, sub_zero] at h1
  have h2 : MvPowerSeries.subst (Sum.elim x (fun _ => (0 : PowerSeries O))) (Φ.F i) = x i := by
    have hcomp := congrFun (MvPowerSeries.subst_comp_subst
      (a := (Sum.elim MvPowerSeries.X (fun _ => 0) : ι ⊕ ι → MvPowerSeries ι O))
      (b := x) (hasSubst_unitR (O := O) (ι := ι)) (hasSubst_ps hx)) (Φ.F i)
    simp only [Function.comp_apply, Φ.add_zero' i, MvPowerSeries.subst_X (hasSubst_ps hx)] at hcomp
    have hfun : (fun s => MvPowerSeries.subst x
        ((Sum.elim MvPowerSeries.X (fun _ => 0) : ι ⊕ ι → MvPowerSeries ι O) s)) =
        Sum.elim x (fun _ => 0) := by
      funext s
      cases s with
      | inl j => simp [MvPowerSeries.subst_X (hasSubst_ps hx)]
      | inr j =>
        simp only [Sum.elim_inr]
        rw [← MvPowerSeries.substAlgHom_apply (hasSubst_ps hx), map_zero]
    rw [hfun] at hcomp
    exact hcomp.symm
  rw [h2] at h1
  rw [sub_eq_iff_eq_add.mp h1, add_comm]

end FormalGroupLaw

section FormalPoints

variable {k : Type} [Field k] {g : ℕ}

/-- `𝒫(R) = { z : Fin g → k[[t]] // ∀ i, constantCoeff (z i) = 0 }` with group law given by `Φ`. -/
structure FormalPointsR (Φ : FormalGroupLaw k (Fin g)) where
  val : Fin g → PowerSeries k
  zero_const : ∀ i, PowerSeries.constantCoeff (val i) = 0

namespace FormalPointsR

variable {Φ : FormalGroupLaw k (Fin g)}

@[ext]
theorem ext {x y : FormalPointsR Φ} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; exact funext h

instance : Zero (FormalPointsR Φ) where
  zero := ⟨0, fun _ => map_zero _⟩

@[simp] lemma val_zero : (0 : FormalPointsR Φ).val = 0 := rfl

lemma hasSubst_pair (x y : FormalPointsR Φ) :
    MvPowerSeries.HasSubst (Sum.elim x.val y.val) :=
  FormalGroupLaw.hasSubst_ps fun s => by
    cases s with
    | inl j => exact x.zero_const j
    | inr j => exact y.zero_const j

/-- Definition-support lemma: substituting formal points with zero constant term into `Φ.F`
has zero constant term. -/
theorem add_zero_const (x y : FormalPointsR Φ) (i : Fin g) :
    PowerSeries.constantCoeff (MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i)) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair x y)
    (fun s => by cases s with | inl j => exact x.zero_const j | inr j => exact y.zero_const j)
    (Φ.zero_constantCoeff i)

noncomputable instance : Add (FormalPointsR Φ) where
  add x y := ⟨fun i => MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i), add_zero_const x y⟩

@[simp] lemma val_add (x y : FormalPointsR Φ) (i : Fin g) :
    (x + y).val i = MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i) := rfl

/-- Structural recursion computing the prefix of coefficients of `-x` in `𝒫(R)` up to degree `n`. -/
noncomputable def negPrefix (x : FormalPointsR Φ) : ℕ → ℕ → Fin g → k :=
  Nat.rec (fun _ _ => 0) (fun n prev =>
    let y_prev : Fin g → PowerSeries k :=
      fun j => PowerSeries.mk fun m => if m < n + 1 then prev m j else 0
    fun m i =>
      if m = n + 1 then
        -(PowerSeries.coeff (n + 1) (MvPowerSeries.subst (Sum.elim x.val y_prev) (Φ.F i)))
      else prev m i)

/-- The `n`-th coefficient tuple of `-x` in `𝒫(R)`. -/
noncomputable def negCoeff (x : FormalPointsR Φ) (n : ℕ) : Fin g → k :=
  negPrefix x n n

private lemma negPrefix_eq_negCoeff (x : FormalPointsR Φ) :
    ∀ n m, m ≤ n → negPrefix x n m = negCoeff x m
  | 0, m, hm => by
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0; rfl
  | n + 1, m, hm => by
    by_cases hmn : m = n + 1
    · subst hmn; rfl
    · have hle : m ≤ n := by omega
      funext i
      change (if m = n + 1 then _ else negPrefix x n m i) = negCoeff x m i
      rw [ite_eq_right_iff.mpr (fun h => absurd h hmn)]
      exact congrFun (negPrefix_eq_negCoeff x n m hle) i

lemma negCoeff_zero (x : FormalPointsR Φ) : negCoeff x 0 = 0 := rfl

lemma negCoeff_succ (x : FormalPointsR Φ) (n : ℕ) (i : Fin g) :
    negCoeff x (n + 1) i =
      -(PowerSeries.coeff (n + 1)
        (MvPowerSeries.subst (Sum.elim x.val (fun j =>
          PowerSeries.mk fun m => if m < n + 1 then negCoeff x m j else 0)) (Φ.F i))) := by
  change (if n + 1 = n + 1 then
      -(PowerSeries.coeff (n + 1)
        (MvPowerSeries.subst (Sum.elim x.val (fun j =>
          PowerSeries.mk fun m => if m < n + 1 then negPrefix x n m j else 0)) (Φ.F i)))
    else negPrefix x n (n + 1) i) = _
  rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  congr 3
  funext s
  cases s with
  | inl j => rfl
  | inr j =>
    simp only [Sum.elim_inr]
    congr 1
    funext m
    by_cases hm : m < n + 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hm h), ite_eq_left_iff.mpr (fun h => absurd hm h)]
      exact congrFun (negPrefix_eq_negCoeff x n m (Nat.lt_succ_iff.mp hm)) j
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm), ite_eq_right_iff.mpr (fun h => absurd h hm)]

noncomputable instance : Neg (FormalPointsR Φ) where
  neg x := ⟨fun i => PowerSeries.mk (fun n => negCoeff x n i),
    fun i => PowerSeries.constantCoeff_mk (f := fun n => negCoeff x n i)⟩

theorem add_zero_R (x : FormalPointsR Φ) : x + 0 = x := by
  apply FormalPointsR.ext
  intro i
  have hcomp := congrFun (MvPowerSeries.subst_comp_subst
    (a := (Sum.elim MvPowerSeries.X (fun _ => 0) : Fin g ⊕ Fin g → MvPowerSeries (Fin g) k))
    (b := x.val) (FormalGroupLaw.hasSubst_unitR (O := k) (ι := Fin g))
    (FormalGroupLaw.hasSubst_ps x.zero_const)) (Φ.F i)
  simp only [Function.comp_apply, Φ.add_zero' i,
    MvPowerSeries.subst_X (FormalGroupLaw.hasSubst_ps x.zero_const)] at hcomp
  have hfun : (fun s => MvPowerSeries.subst x.val
      ((Sum.elim MvPowerSeries.X (fun _ => 0) : Fin g ⊕ Fin g → MvPowerSeries (Fin g) k) s)) =
      Sum.elim x.val (0 : Fin g → PowerSeries k) := by
    funext s
    cases s with
    | inl j => simp [MvPowerSeries.subst_X (FormalGroupLaw.hasSubst_ps x.zero_const)]
    | inr j =>
      simp only [Sum.elim_inr, Pi.zero_apply]
      rw [← MvPowerSeries.substAlgHom_apply (FormalGroupLaw.hasSubst_ps x.zero_const), map_zero]
  rw [hfun] at hcomp
  exact hcomp.symm

theorem add_comm_R (x y : FormalPointsR Φ) : x + y = y + x := by
  apply FormalPointsR.ext
  intro i
  have hxy := hasSubst_pair x y
  have hcomp := congrFun (MvPowerSeries.subst_comp_subst
    (a := fun s : Fin g ⊕ Fin g => (MvPowerSeries.X s.swap : MvPowerSeries (Fin g ⊕ Fin g) k))
    (b := Sum.elim x.val y.val)
    (FormalGroupLaw.hasSubst_swap (O := k) (ι := Fin g)) hxy) (Φ.F i)
  simp only [Function.comp_apply, Φ.comm' i] at hcomp
  have hfun : (fun s : Fin g ⊕ Fin g => MvPowerSeries.subst (Sum.elim x.val y.val)
      (MvPowerSeries.X s.swap : MvPowerSeries (Fin g ⊕ Fin g) k)) = Sum.elim y.val x.val := by
    funext s
    cases s with
    | inl j => simp [MvPowerSeries.subst_X hxy]
    | inr j => simp [MvPowerSeries.subst_X hxy]
  rw [hfun] at hcomp
  exact hcomp

theorem zero_add_R (x : FormalPointsR Φ) : 0 + x = x := by
  rw [add_comm_R, add_zero_R]

theorem add_assoc_R (x y z : FormalPointsR Φ) : x + y + z = x + (y + z) := by
  apply FormalPointsR.ext
  intro i
  let xyz : Fin g ⊕ Fin g ⊕ Fin g → PowerSeries k := Sum.elim x.val (Sum.elim y.val z.val)
  have hxyz : MvPowerSeries.HasSubst xyz :=
    FormalGroupLaw.hasSubst_ps fun s => by
      rcases s with j | j | j
      · exact x.zero_const j
      · exact y.zero_const j
      · exact z.zero_const j
  have hL := congrFun (MvPowerSeries.subst_comp_subst (Φ.hasSubst_assocLeft) hxyz) (Φ.F i)
  have hR := congrFun (MvPowerSeries.subst_comp_subst (Φ.hasSubst_assocRight) hxyz) (Φ.F i)
  simp only [Function.comp_apply] at hL hR
  rw [Φ.assoc' i] at hL
  have hfunL : (fun s => MvPowerSeries.subst xyz (assocLeftFam Φ.F s)) =
      Sum.elim (x + y).val z.val := by
    funext s
    cases s with
    | inl j =>
      simp only [assocLeftFam, Sum.elim_inl, val_add]
      have hsub := congrFun (MvPowerSeries.subst_comp_subst
        (FormalGroupLaw.hasSubst_emb12 (O := k) (ι := Fin g)) hxyz) (Φ.F j)
      simp only [Function.comp_apply] at hsub
      rw [hsub]
      congr 1
      funext t
      cases t <;> simp [xyz, MvPowerSeries.subst_X hxyz]
    | inr j => simp [assocLeftFam, xyz, MvPowerSeries.subst_X hxyz]
  have hfunR : (fun s => MvPowerSeries.subst xyz (assocRightFam Φ.F s)) =
      Sum.elim x.val (y + z).val := by
    funext s
    cases s with
    | inl j => simp [assocRightFam, xyz, MvPowerSeries.subst_X hxyz]
    | inr j =>
      simp only [assocRightFam, Sum.elim_inr, val_add]
      have hsub := congrFun (MvPowerSeries.subst_comp_subst
        (FormalGroupLaw.hasSubst_emb23 (O := k) (ι := Fin g)) hxyz) (Φ.F j)
      simp only [Function.comp_apply] at hsub
      rw [hsub]
      congr 1
      funext t
      cases t <;> simp [xyz, MvPowerSeries.subst_X hxyz]
  rw [hfunL] at hL
  rw [hfunR] at hR
  exact hL.symm.trans hR

theorem add_neg_cancel_R (x : FormalPointsR Φ) : x + (-x) = 0 := by
  apply FormalPointsR.ext
  intro i
  apply PowerSeries.ext
  intro n
  rw [val_add, val_zero, Pi.zero_apply, map_zero]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact (x + (-x)).zero_const i
  | succ n =>
    let y_prev : Fin g → PowerSeries k :=
      fun j => PowerSeries.mk fun m => if m < n + 1 then negCoeff x m j else 0
    have hyp : ∀ j, PowerSeries.constantCoeff (y_prev j) = 0 := fun j => by
      simp [y_prev, negCoeff_zero]
    have hcongr := Φ.coeff_subst_F_congr x.zero_const (-x).zero_const hyp (n := n + 1)
      (fun j m hm => by
        change PowerSeries.coeff m (PowerSeries.mk fun r => negCoeff x r j) =
          PowerSeries.coeff m (y_prev j)
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_left_iff.mpr (fun h => absurd hm h)]) i
    have hyprev_n : PowerSeries.coeff (n + 1) (y_prev i) = 0 := by simp [y_prev]
    rw [hyprev_n, sub_zero] at hcongr
    have hneg_n : PowerSeries.coeff (n + 1) ((-x).val i) =
        -(PowerSeries.coeff (n + 1) (MvPowerSeries.subst (Sum.elim x.val y_prev) (Φ.F i))) := by
      change PowerSeries.coeff (n + 1) (PowerSeries.mk fun r => negCoeff x r i) = _
      rw [PowerSeries.coeff_mk]
      exact negCoeff_succ x n i
    rw [hneg_n] at hcongr
    linear_combination hcongr

/-- Definition-support lemma: the five `AddCommGroup` laws on `FormalPointsR Φ`. -/
theorem group_laws :
    (∀ x y z : FormalPointsR Φ, x + y + z = x + (y + z)) ∧
    (∀ x : FormalPointsR Φ, 0 + x = x) ∧
    (∀ x : FormalPointsR Φ, x + 0 = x) ∧
    (∀ x y : FormalPointsR Φ, x + y = y + x) ∧
    (∀ x : FormalPointsR Φ, -x + x = 0) :=
  ⟨add_assoc_R, zero_add_R, add_zero_R, add_comm_R, fun x => (add_comm_R (-x) x).trans (add_neg_cancel_R x)⟩

noncomputable instance instAddCommGroup : AddCommGroup (FormalPointsR Φ) where
  add_assoc := (group_laws (Φ := Φ)).1
  zero_add := (group_laws (Φ := Φ)).2.1
  add_zero := (group_laws (Φ := Φ)).2.2.1
  add_comm := (group_laws (Φ := Φ)).2.2.2.1
  neg_add_cancel := (group_laws (Φ := Φ)).2.2.2.2
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Underlying map of the `q`-Frobenius endomorphism on `𝒫(R)`. -/
noncomputable def frobRFun [Fintype k] (Φ : FormalGroupLaw k (Fin g)) (x : FormalPointsR Φ) :
    FormalPointsR Φ :=
  ⟨fun i => x.val i ^ Fintype.card k,
    fun i => (map_pow _ _ _).trans
      ((congrArg (· ^ Fintype.card k) (x.zero_const i)).trans (zero_pow Fintype.card_ne_zero))⟩

/-- Definition-support lemma: `frobRFun Φ` preserves `0` and `+` on `𝒫(R)`. -/
theorem frobR_laws [Fintype k] (Φ : FormalGroupLaw k (Fin g)) :
    frobRFun Φ 0 = 0 ∧ ∀ x y : FormalPointsR Φ, frobRFun Φ (x + y) = frobRFun Φ x + frobRFun Φ y := by
  refine ⟨?_, ?_⟩
  · apply FormalPointsR.ext; intro i
    simp [frobRFun, zero_pow Fintype.card_ne_zero]
  · intro x y
    apply FormalPointsR.ext; intro i
    have hxy := hasSubst_pair x y
    have hexp : ∀ f : PowerSeries k, f ^ Fintype.card k =
        PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero f :=
      fun f => (FiniteField.PowerSeries.expand_card f).symm
    have hxyq : MvPowerSeries.HasSubst (fun s : Fin g ⊕ Fin g =>
        PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (Sum.elim x.val y.val s)) :=
      FormalGroupLaw.hasSubst_ps fun s => by
        rw [← hexp, map_pow]
        cases s with
        | inl j => rw [Sum.elim_inl, x.zero_const j, zero_pow Fintype.card_ne_zero]
        | inr j => rw [Sum.elim_inr, y.zero_const j, zero_pow Fintype.card_ne_zero]
    change (MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i)) ^ Fintype.card k =
      MvPowerSeries.subst (Sum.elim (fun j => x.val j ^ Fintype.card k)
        (fun j => y.val j ^ Fintype.card k)) (Φ.F i)
    rw [hexp]
    rw [show Sum.elim (fun j => x.val j ^ Fintype.card k) (fun j => y.val j ^ Fintype.card k) =
        fun s => PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (Sum.elim x.val y.val s) by
      funext s; cases s <;> simp [hexp]]
    apply PowerSeries.ext
    intro n
    have hlhs : PowerSeries.coeff n (PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero
        (MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i))) =
        if Fintype.card k ∣ n then
          PowerSeries.coeff (n / Fintype.card k) (MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i))
        else 0 := by
      split_ifs with hdvd
      · obtain ⟨m, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left m Fintype.card_pos, PowerSeries.coeff_expand_mul]
      · exact PowerSeries.coeff_expand_of_not_dvd _ _ _ hdvd
    rw [hlhs]
    have hrhs : PowerSeries.coeff n (MvPowerSeries.subst
        (fun s => PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (Sum.elim x.val y.val s))
        (Φ.F i)) =
        ∑ᶠ e : Fin g ⊕ Fin g →₀ ℕ, MvPowerSeries.coeff e (Φ.F i) *
          PowerSeries.coeff n (e.prod fun s m =>
            PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (Sum.elim x.val y.val s) ^ m) := by
      simpa [PowerSeries.coeff, smul_eq_mul] using
        MvPowerSeries.coeff_subst hxyq (Φ.F i) (Finsupp.single () n)
    rw [hrhs]
    have hprod_eq : ∀ e : Fin g ⊕ Fin g →₀ ℕ,
        (e.prod fun s m =>
          PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (Sum.elim x.val y.val s) ^ m) =
        PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero
          (e.prod fun s m => Sum.elim x.val y.val s ^ m) := fun e => by
      rw [map_finsuppProd]
      exact Finsupp.prod_congr fun s _ => (map_pow _ _ _).symm
    simp_rw [hprod_eq]
    split_ifs with hdvd
    · obtain ⟨m, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left m Fintype.card_pos]
      have hsubm : PowerSeries.coeff m (MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i)) =
          ∑ᶠ e : Fin g ⊕ Fin g →₀ ℕ, MvPowerSeries.coeff e (Φ.F i) *
            PowerSeries.coeff m (e.prod fun s r => Sum.elim x.val y.val s ^ r) := by
        simpa [PowerSeries.coeff, smul_eq_mul] using
          MvPowerSeries.coeff_subst hxy (Φ.F i) (Finsupp.single () m)
      rw [hsubm]
      exact finsum_congr fun e => by rw [PowerSeries.coeff_expand_mul]
    · symm
      exact finsum_eq_zero_of_forall_eq_zero fun e => by
        rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hdvd, mul_zero]

/-- Over `k = 𝔽_q`, raising every coordinate to the `q`-th power is an injective group
endomorphism `F : 𝒫(R) →+ 𝒫(R)`. -/
noncomputable def frobR [Fintype k] (Φ : FormalGroupLaw k (Fin g)) :
    FormalPointsR Φ →+ FormalPointsR Φ where
  toFun := frobRFun Φ
  map_zero' := (frobR_laws Φ).1
  map_add' := (frobR_laws Φ).2

theorem frobR_injective [Fintype k] (Φ : FormalGroupLaw k (Fin g)) :
    Function.Injective (frobR Φ) := by
  intro x y hxy
  apply FormalPointsR.ext
  intro i
  apply PowerSeries.ext
  intro d
  have h := congrArg (fun z : FormalPointsR Φ =>
    PowerSeries.coeff (Fintype.card k * d) (z.val i)) hxy
  change PowerSeries.coeff (Fintype.card k * d) (x.val i ^ Fintype.card k) =
    PowerSeries.coeff (Fintype.card k * d) (y.val i ^ Fintype.card k) at h
  rw [← FiniteField.PowerSeries.expand_card, ← FiniteField.PowerSeries.expand_card,
    PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at h
  exact h

end FormalPointsR

section DirectLimit

variable [Fintype k] (Φ : FormalGroupLaw k (Fin g))

/-- Equivalence relation on `ℕ × 𝒫(R)`: `(n, z) ~ (m, w)` means `F^{-n} z = F^{-m} w`,
i.e., `F^m z = F^n w`. -/
def frobRel (a b : ℕ × FormalPointsR Φ) : Prop :=
  (⇑(FormalPointsR.frobR Φ))^[b.1] a.2 = (⇑(FormalPointsR.frobR Φ))^[a.1] b.2

/-- Definition-support lemma: `frobRel Φ` is an equivalence relation. -/
theorem frobRel_equiv : Equivalence (frobRel Φ) where
  refl _ := rfl
  symm h := h.symm
  trans {a b c} hab hbc := by
    unfold frobRel at hab hbc ⊢
    have hinj : Function.Injective ((⇑(FormalPointsR.frobR Φ))^[b.1]) :=
      (FormalPointsR.frobR_injective Φ).iterate b.1
    apply hinj
    calc (⇑(FormalPointsR.frobR Φ))^[b.1] ((⇑(FormalPointsR.frobR Φ))^[c.1] a.2)
        = (⇑(FormalPointsR.frobR Φ))^[c.1] ((⇑(FormalPointsR.frobR Φ))^[b.1] a.2) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
      _ = (⇑(FormalPointsR.frobR Φ))^[c.1] ((⇑(FormalPointsR.frobR Φ))^[a.1] b.2) := by rw [hab]
      _ = (⇑(FormalPointsR.frobR Φ))^[a.1] ((⇑(FormalPointsR.frobR Φ))^[c.1] b.2) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
      _ = (⇑(FormalPointsR.frobR Φ))^[a.1] ((⇑(FormalPointsR.frobR Φ))^[b.1] c.2) := by rw [hbc]
      _ = (⇑(FormalPointsR.frobR Φ))^[b.1] ((⇑(FormalPointsR.frobR Φ))^[a.1] c.2) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

def frobSetoid : Setoid (ℕ × FormalPointsR Φ) :=
  ⟨frobRel Φ, frobRel_equiv Φ⟩

/-- Concrete group of formal points `𝒫(R_∞) = ⋃_{n ≥ 0} F^{-n} 𝒫(R)`. -/
def FormalPointsInf : Type := Quotient (frobSetoid Φ)

namespace FormalPointsInf

variable {Φ}

/-- Representative `F^{-n} z` in `𝒫(R_∞)`. -/
def mk (n : ℕ) (z : FormalPointsR Φ) : FormalPointsInf Φ :=
  Quotient.mk (frobSetoid Φ) (n, z)

lemma mk_eq_iff {n m : ℕ} {z w : FormalPointsR Φ} :
    mk n z = mk m w ↔ (⇑(FormalPointsR.frobR Φ))^[m] z = (⇑(FormalPointsR.frobR Φ))^[n] w :=
  Quotient.eq (r := frobSetoid Φ)

private lemma frobR_iter_add (n : ℕ) (x y : FormalPointsR Φ) :
    (⇑(FormalPointsR.frobR Φ))^[n] (x + y) =
      (⇑(FormalPointsR.frobR Φ))^[n] x + (⇑(FormalPointsR.frobR Φ))^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma frobR_iter_zero (n : ℕ) :
    (⇑(FormalPointsR.frobR Φ))^[n] (0 : FormalPointsR Φ) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma frobR_iter_neg (n : ℕ) (x : FormalPointsR Φ) :
    (⇑(FormalPointsR.frobR Φ))^[n] (-x) = -((⇑(FormalPointsR.frobR Φ))^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_neg]

instance : Zero (FormalPointsInf Φ) := ⟨mk 0 0⟩

/-- Definition-support lemma: addition and negation respect `frobSetoid Φ`. -/
theorem ops_wd :
    (∀ a₁ b₁ a₂ b₂ : ℕ × FormalPointsR Φ, frobRel Φ a₁ a₂ → frobRel Φ b₁ b₂ →
      mk (a₁.1 + b₁.1) ((⇑(FormalPointsR.frobR Φ))^[b₁.1] a₁.2 + (⇑(FormalPointsR.frobR Φ))^[a₁.1] b₁.2) =
      mk (a₂.1 + b₂.1) ((⇑(FormalPointsR.frobR Φ))^[b₂.1] a₂.2 + (⇑(FormalPointsR.frobR Φ))^[a₂.1] b₂.2)) ∧
    (∀ a b : ℕ × FormalPointsR Φ, frobRel Φ a b → mk a.1 (-a.2) = mk b.1 (-b.2)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ ⟨m₁, y₁⟩ ⟨m₂, y₂⟩ h1 h2
    change (⇑(FormalPointsR.frobR Φ))^[m₁] x₁ = (⇑(FormalPointsR.frobR Φ))^[n₁] y₁ at h1
    change (⇑(FormalPointsR.frobR Φ))^[m₂] x₂ = (⇑(FormalPointsR.frobR Φ))^[n₂] y₂ at h2
    rw [mk_eq_iff, frobR_iter_add, frobR_iter_add]
    congr 1
    · calc (⇑(FormalPointsR.frobR Φ))^[m₁ + m₂] ((⇑(FormalPointsR.frobR Φ))^[n₂] x₁)
          = (⇑(FormalPointsR.frobR Φ))^[m₂ + n₂] ((⇑(FormalPointsR.frobR Φ))^[m₁] x₁) := by
            rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega
        _ = (⇑(FormalPointsR.frobR Φ))^[m₂ + n₂] ((⇑(FormalPointsR.frobR Φ))^[n₁] y₁) := by rw [h1]
        _ = (⇑(FormalPointsR.frobR Φ))^[n₁ + n₂] ((⇑(FormalPointsR.frobR Φ))^[m₂] y₁) := by
            rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega
    · calc (⇑(FormalPointsR.frobR Φ))^[m₁ + m₂] ((⇑(FormalPointsR.frobR Φ))^[n₁] x₂)
          = (⇑(FormalPointsR.frobR Φ))^[m₁ + n₁] ((⇑(FormalPointsR.frobR Φ))^[m₂] x₂) := by
            rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega
        _ = (⇑(FormalPointsR.frobR Φ))^[m₁ + n₁] ((⇑(FormalPointsR.frobR Φ))^[n₂] y₂) := by rw [h2]
        _ = (⇑(FormalPointsR.frobR Φ))^[n₁ + n₂] ((⇑(FormalPointsR.frobR Φ))^[m₁] y₂) := by
            rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega
  · rintro ⟨n, x⟩ ⟨m, y⟩ h
    change (⇑(FormalPointsR.frobR Φ))^[m] x = (⇑(FormalPointsR.frobR Φ))^[n] y at h
    rw [mk_eq_iff, frobR_iter_neg, frobR_iter_neg, h]

noncomputable instance : Add (FormalPointsInf Φ) where
  add := Quotient.lift₂
    (fun a b => mk (a.1 + b.1) ((⇑(FormalPointsR.frobR Φ))^[b.1] a.2 +
      (⇑(FormalPointsR.frobR Φ))^[a.1] b.2))
    (ops_wd (Φ := Φ)).1

noncomputable instance : Neg (FormalPointsInf Φ) where
  neg := Quotient.lift (fun a => mk a.1 (-a.2)) (ops_wd (Φ := Φ)).2

lemma mk_add (n m : ℕ) (x y : FormalPointsR Φ) :
    mk n x + mk m y =
      mk (n + m) ((⇑(FormalPointsR.frobR Φ))^[m] x + (⇑(FormalPointsR.frobR Φ))^[n] y) := rfl

lemma mk_neg (n : ℕ) (x : FormalPointsR Φ) : -(mk n x) = mk n (-x) := rfl

/-- Definition-support lemma: the five `AddCommGroup` laws on `FormalPointsInf Φ`. -/
theorem group_laws :
    (∀ a b c : FormalPointsInf Φ, a + b + c = a + (b + c)) ∧
    (∀ a : FormalPointsInf Φ, 0 + a = a) ∧
    (∀ a : FormalPointsInf Φ, a + 0 = a) ∧
    (∀ a b : FormalPointsInf Φ, a + b = b + a) ∧
    (∀ a : FormalPointsInf Φ, -a + a = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    induction c using Quotient.ind with | _ c =>
    rcases a with ⟨n₁, x₁⟩; rcases b with ⟨n₂, x₂⟩; rcases c with ⟨n₃, x₃⟩
    change mk _ _ = mk _ _
    rw [mk_eq_iff]
    simp only [frobR_iter_add, ← Function.iterate_add_apply]
    rw [add_assoc]
    congr 1
    · congr 1; omega
    · congr 1
      · congr 1; omega
      · congr 1; omega
  · intro a
    induction a using Quotient.ind with | _ a =>
    rcases a with ⟨n, x⟩
    change mk (0 + n) _ = mk n x
    rw [mk_eq_iff]
    simp
  · intro a
    induction a using Quotient.ind with | _ a =>
    rcases a with ⟨n, x⟩
    change mk (n + 0) _ = mk n x
    rw [mk_eq_iff]
    simp
  · intro a b
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    rcases a with ⟨n, x⟩; rcases b with ⟨m, y⟩
    change mk _ _ = mk _ _
    rw [mk_eq_iff, add_comm n m, add_comm ((⇑(FormalPointsR.frobR Φ))^[m] x)]
  · intro a
    induction a using Quotient.ind with | _ a =>
    rcases a with ⟨n, x⟩
    change mk (n + n) _ = mk 0 0
    rw [mk_eq_iff]
    simp

noncomputable instance instAddCommGroup : AddCommGroup (FormalPointsInf Φ) where
  add_assoc := (group_laws (Φ := Φ)).1
  zero_add := (group_laws (Φ := Φ)).2.1
  add_zero := (group_laws (Φ := Φ)).2.2.1
  add_comm := (group_laws (Φ := Φ)).2.2.2.1
  neg_add_cancel := (group_laws (Φ := Φ)).2.2.2.2
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Definition-support lemma: well-definedness and homomorphism/inverse laws for `ofR` and `frobInf`. -/
theorem ofR_frobInf_laws :
    (∀ x y : FormalPointsR Φ, mk 0 (x + y) = mk 0 x + mk 0 y) ∧
    (∀ a b : ℕ × FormalPointsR Φ, frobRel Φ a b →
      mk a.1 (FormalPointsR.frobR Φ a.2) = mk b.1 (FormalPointsR.frobR Φ b.2)) ∧
    (∀ a b : ℕ × FormalPointsR Φ, frobRel Φ a b → mk (a.1 + 1) a.2 = mk (b.1 + 1) b.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    change mk 0 (x + y) = mk (0 + 0) _
    simp
  · rintro ⟨n, x⟩ ⟨m, y⟩ h
    change (⇑(FormalPointsR.frobR Φ))^[m] x = (⇑(FormalPointsR.frobR Φ))^[n] y at h
    rw [mk_eq_iff, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
      ← Function.iterate_succ_apply, Function.iterate_succ_apply', h]
  · rintro ⟨n, x⟩ ⟨m, y⟩ h
    change (⇑(FormalPointsR.frobR Φ))^[m] x = (⇑(FormalPointsR.frobR Φ))^[n] y at h
    rw [mk_eq_iff, Function.iterate_succ_apply', Function.iterate_succ_apply', h]

/-- Canonical embedding `𝒫(R) ↪ 𝒫(R_∞)`. -/
noncomputable def ofR : FormalPointsR Φ →+ FormalPointsInf Φ where
  toFun z := mk 0 z
  map_zero' := rfl
  map_add' := (ofR_frobInf_laws (Φ := Φ)).1

/-- Forward and inverse maps of `frobInf` on `𝒫(R_∞)`. -/
noncomputable def frobInfToFun : FormalPointsInf Φ → FormalPointsInf Φ :=
  Quotient.lift (fun a => mk a.1 (FormalPointsR.frobR Φ a.2)) (ofR_frobInf_laws (Φ := Φ)).2.1

noncomputable def frobInfInvFun : FormalPointsInf Φ → FormalPointsInf Φ :=
  Quotient.lift (fun a => mk (a.1 + 1) a.2) (ofR_frobInf_laws (Φ := Φ)).2.2

/-- Definition-support lemma: `frobInfToFun` and `frobInfInvFun` are inverse automorphisms. -/
theorem frobInf_equiv_laws :
    (∀ a : FormalPointsInf Φ, frobInfInvFun (frobInfToFun a) = a) ∧
    (∀ a : FormalPointsInf Φ, frobInfToFun (frobInfInvFun a) = a) ∧
    (∀ a b : FormalPointsInf Φ, frobInfToFun (a + b) = frobInfToFun a + frobInfToFun b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    induction a using Quotient.ind with | _ a =>
    rcases a with ⟨n, x⟩
    change mk (n + 1) (FormalPointsR.frobR Φ x) = mk n x
    rw [mk_eq_iff, Function.iterate_succ_apply]
  · intro a
    induction a using Quotient.ind with | _ a =>
    rcases a with ⟨n, x⟩
    change mk (n + 1) (FormalPointsR.frobR Φ x) = mk n x
    rw [mk_eq_iff, Function.iterate_succ_apply]
  · intro a b
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    rcases a with ⟨n, x⟩; rcases b with ⟨m, y⟩
    change mk (n + m) (FormalPointsR.frobR Φ _) = mk (n + m) _
    rw [map_add, ← Function.iterate_succ_apply' (⇑(FormalPointsR.frobR Φ)),
      Function.iterate_succ_apply (⇑(FormalPointsR.frobR Φ)),
      ← Function.iterate_succ_apply' (⇑(FormalPointsR.frobR Φ)),
      Function.iterate_succ_apply (⇑(FormalPointsR.frobR Φ))]

/-- The Frobenius automorphism `F : 𝒫(R_∞) ≃+ 𝒫(R_∞)`. -/
noncomputable def frobInf : FormalPointsInf Φ ≃+ FormalPointsInf Φ where
  toFun := frobInfToFun
  invFun := frobInfInvFun
  left_inv := (frobInf_equiv_laws (Φ := Φ)).1
  right_inv := (frobInf_equiv_laws (Φ := Φ)).2.1
  map_add' := (frobInf_equiv_laws (Φ := Φ)).2.2

lemma frobInf_mk (n : ℕ) (z : FormalPointsR Φ) :
    frobInf (mk n z) = mk n (FormalPointsR.frobR Φ z) := rfl

lemma frobInf_iter_mk (m n : ℕ) (z : FormalPointsR Φ) :
    (⇑(frobInf (Φ := Φ)))^[m] (mk n z) = mk n ((⇑(FormalPointsR.frobR Φ))^[m] z) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, frobInf_mk, Function.iterate_succ_apply']

/-- Definition-support lemma: every element of `𝒫(R_∞)` enters `𝒫(R)` under some power of `F`. -/
theorem frobInf_pow_mem_range (x : FormalPointsInf Φ) :
    ∃ n : ℕ, (⇑(frobInf (Φ := Φ)))^[n] x ∈ ofR.range := by
  induction x using Quotient.ind with | _ a =>
  rcases a with ⟨n, z⟩
  refine ⟨n, z, ?_⟩
  change mk 0 z = (⇑(frobInf (Φ := Φ)))^[n] (mk n z)
  rw [frobInf_iter_mk, mk_eq_iff, Function.iterate_zero_apply]

/-- Coordinates of a formal point in `𝒫(R) ⊆ 𝒫(R_∞)` (and `0` outside `𝒫(R)`). -/
noncomputable def coord (x : FormalPointsInf Φ) : Fin g → PowerSeries k :=
  open Classical in
  if h : x ∈ ofR.range then h.choose.val else 0

/-- Level-`n` coordinates of `x ∈ 𝒫(R_n)`: simply `coord (F^n x)`. -/
noncomputable def levCoord (n : ℕ) (x : FormalPointsInf Φ) : Fin g → PowerSeries k :=
  coord ((⇑(frobInf (Φ := Φ)))^[n] x)

end FormalPointsInf

end DirectLimit

end FormalPoints

/-! ## 3. Continuous `ℤ_p`-module action on `𝒫(R)` and `𝒫(R_∞)` -/

section Vanish

variable {k : Type} [Field k] {g : ℕ} {Φ : FormalGroupLaw k (Fin g)}

/-- Every coordinate of `x` vanishes in degrees `< d`. -/
def VanishLt (x : FormalPointsR Φ) (d : ℕ) : Prop :=
  ∀ i : Fin g, ∀ m < d, PowerSeries.coeff m (x.val i) = 0

lemma vanishLt_one (x : FormalPointsR Φ) : VanishLt x 1 := by
  intro i m hm
  have hm0 : m = 0 := by omega
  subst hm0
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact x.zero_const i

lemma vanishLt_zero (d : ℕ) : VanishLt (0 : FormalPointsR Φ) d := fun _ _ _ => map_zero _

lemma vanishLt_mono {x : FormalPointsR Φ} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (hx : VanishLt x d₂) :
    VanishLt x d₁ := fun i m hm => hx i m (lt_of_lt_of_le hm h)

lemma vanishLt_add {x y : FormalPointsR Φ} {d : ℕ} (hx : VanishLt x d) (hy : VanishLt y d) :
    VanishLt (x + y) d := by
  intro i m hm
  rw [FormalPointsR.val_add,
    Φ.coeff_subst_F_of_vanish_lt x.zero_const y.zero_const (n := m)
      (fun s r hr => hx s r (lt_trans hr hm)) (fun s r hr => hy s r (lt_trans hr hm)) i,
    hx i m hm, hy i m hm, add_zero]

lemma coeff_add_of_vanishLt {x y : FormalPointsR Φ} {d : ℕ}
    (hx : VanishLt x d) (hy : VanishLt y d) (i : Fin g) :
    PowerSeries.coeff d ((x + y).val i) =
      PowerSeries.coeff d (x.val i) + PowerSeries.coeff d (y.val i) :=
  Φ.coeff_subst_F_of_vanish_lt x.zero_const y.zero_const hx hy i

lemma vanishLt_nsmul {x : FormalPointsR Φ} {d : ℕ} (hx : VanishLt x d) (n : ℕ) :
    VanishLt (n • x) d := by
  induction n with
  | zero => simpa using vanishLt_zero (Φ := Φ) d
  | succ n ih =>
    rw [succ_nsmul]
    exact vanishLt_add ih hx

lemma coeff_nsmul_of_vanishLt {x : FormalPointsR Φ} {d : ℕ} (hx : VanishLt x d) (n : ℕ)
    (i : Fin g) :
    PowerSeries.coeff d ((n • x).val i) = (n : k) * PowerSeries.coeff d (x.val i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, coeff_add_of_vanishLt (vanishLt_nsmul hx n) hx i, ih]
    push_cast
    ring

lemma coeff_add_eq_of_vanishLt (y : FormalPointsR Φ) {x : FormalPointsR Φ} {d : ℕ}
    (hx : VanishLt x d) (i : Fin g) {m : ℕ} (hm : m < d) :
    PowerSeries.coeff m ((y + x).val i) = PowerSeries.coeff m (y.val i) := by
  have h1 := Φ.coeff_subst_F_congr y.zero_const x.zero_const (fun _ => map_zero _) (n := m)
    (fun s r hr => by rw [hx s r (lt_trans hr hm), map_zero]) i
  rw [hx i m hm, sub_zero, map_zero, sub_zero] at h1
  have h2 : MvPowerSeries.subst (Sum.elim y.val (fun _ => (0 : PowerSeries k))) (Φ.F i) = y.val i := by
    exact congrArg (fun z : FormalPointsR Φ => z.val i) (add_zero y)
  rw [h2] at h1
  exact h1

lemma vanishLt_neg {x : FormalPointsR Φ} {d : ℕ} (hx : VanishLt x d) : VanishLt (-x) d := by
  intro i m hm
  suffices h : ∀ r < d, ∀ s : Fin g, PowerSeries.coeff r ((-x).val s) = 0 from h m hm i
  intro r hr
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro s
    have h0 : PowerSeries.coeff r ((x + (-x)).val s) = 0 := by
      rw [add_neg_cancel]; exact map_zero _
    have h1 := Φ.coeff_subst_F_of_vanish_lt x.zero_const (-x).zero_const (n := r)
      (fun j l hl => hx j l (lt_trans hl hr))
      (fun j l hl => ih l hl (lt_trans hl hr) j) s
    rw [FormalPointsR.val_add] at h0
    rw [hx s r hr, zero_add] at h1
    exact h1.symm.trans h0

theorem vanishLt_p_nsmul {p : ℕ} [CharP k p] {x : FormalPointsR Φ} {d : ℕ}
    (hx : VanishLt x d) : VanishLt (p • x) (d + 1) := by
  intro i m hm
  by_cases hmd : m < d
  · exact vanishLt_nsmul hx p i m hmd
  · have hmeq : m = d := by omega
    subst hmeq
    rw [coeff_nsmul_of_vanishLt hx p i, CharP.cast_eq_zero k p, zero_mul]

theorem vanishLt_pow_p_nsmul {p : ℕ} [CharP k p] (x : FormalPointsR Φ) (m : ℕ) :
    VanishLt ((p ^ m) • x) (m + 1) := by
  induction m with
  | zero => simpa using vanishLt_one x
  | succ m ih =>
    rw [pow_succ, mul_nsmul]
    exact vanishLt_p_nsmul (p := p) ih

theorem coeff_nsmul_eq_of_modEq {p : ℕ} [CharP k p] (x : FormalPointsR Φ)
    {n₁ n₂ d : ℕ} (hmod : n₁ ≡ n₂ [MOD p ^ d]) (i : Fin g) {m : ℕ} (hm : m < d) :
    PowerSeries.coeff m ((n₁ • x).val i) = PowerSeries.coeff m ((n₂ • x).val i) := by
  rcases le_total n₁ n₂ with hle | hle
  · obtain ⟨r, hr⟩ : p ^ d ∣ n₂ - n₁ := (Nat.modEq_iff_dvd' hle).mp hmod
    have heq : n₂ = n₁ + p ^ d * r := by omega
    rw [heq, add_nsmul, mul_nsmul]
    exact (coeff_add_eq_of_vanishLt (n₁ • x)
      (vanishLt_nsmul (vanishLt_mono (by omega : d ≤ d + 1) (vanishLt_pow_p_nsmul (p := p) x d)) r)
      i hm).symm
  · obtain ⟨r, hr⟩ : p ^ d ∣ n₁ - n₂ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have heq : n₁ = n₂ + p ^ d * r := by omega
    rw [heq, add_nsmul, mul_nsmul]
    exact coeff_add_eq_of_vanishLt (n₂ • x)
      (vanishLt_nsmul (vanishLt_mono (by omega : d ≤ d + 1) (vanishLt_pow_p_nsmul (p := p) x d)) r)
      i hm

end Vanish

section PadicModule

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
variable [TopologicalSpace k] [DiscreteTopology k] {g : ℕ}
variable {Φ : FormalGroupLaw k (Fin g)}

/-- Explicit `ℤ_[p]`-scalar multiplication on `𝒫(R)`:
`coeff d ((a • x).val i) = coeff d ((PadicInt.appr a (d + 1) • x).val i)`. -/
noncomputable def smulR (a : ℤ_[p]) (x : FormalPointsR Φ) : FormalPointsR Φ where
  val i := PowerSeries.mk fun d =>
    PowerSeries.coeff d ((PadicInt.appr a (d + 1) • x).val i)
  zero_const i :=
    (PowerSeries.constantCoeff_mk (f := fun d =>
      PowerSeries.coeff d ((PadicInt.appr a (d + 1) • x).val i))).trans
      ((congrFun PowerSeries.coeff_zero_eq_constantCoeff _).trans ((PadicInt.appr a 1 • x).zero_const i))

omit [CharP k p] [TopologicalSpace k] [DiscreteTopology k] in
lemma coeff_smulR (a : ℤ_[p]) (x : FormalPointsR Φ) (i : Fin g) (d : ℕ) :
    PowerSeries.coeff d ((smulR a x).val i) =
      PowerSeries.coeff d ((PadicInt.appr a (d + 1) • x).val i) := by
  simp [smulR]

private lemma nat_modEq_of_padicInt_dvd {m n₁ n₂ : ℕ}
    (h : ((p : ℤ_[p]) ^ m) ∣ (n₁ : ℤ_[p]) - (n₂ : ℤ_[p])) : n₁ ≡ n₂ [MOD p ^ m] := by
  have h0 : PadicInt.toZModPow m ((n₁ : ℤ_[p]) - (n₂ : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact h
  rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at h0
  exact (ZMod.natCast_eq_natCast_iff n₁ n₂ (p ^ m)).mp h0

omit [TopologicalSpace k] [DiscreteTopology k] in
lemma coeff_smulR_eq_of_dvd (a : ℤ_[p]) (x : FormalPointsR Φ) (n : ℕ) (i : Fin g) (d : ℕ)
    (h : (p : ℤ_[p]) ^ (d + 1) ∣ a - (n : ℤ_[p])) :
    PowerSeries.coeff d ((smulR a x).val i) = PowerSeries.coeff d ((n • x).val i) := by
  rw [coeff_smulR]
  apply coeff_nsmul_eq_of_modEq (p := p) x _ i (Nat.lt_succ_self d)
  have h1 : (p : ℤ_[p]) ^ (d + 1) ∣ a - (PadicInt.appr a (d + 1) : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec (d + 1) a)
  have hsub : (p : ℤ_[p]) ^ (d + 1) ∣
      (PadicInt.appr a (d + 1) : ℤ_[p]) - (n : ℤ_[p]) := by
    have := dvd_sub h h1
    simpa [sub_sub_sub_cancel_left] using this
  exact nat_modEq_of_padicInt_dvd hsub

omit [TopologicalSpace k] [DiscreteTopology k] in
lemma smulR_natCast (n : ℕ) (x : FormalPointsR Φ) : smulR (n : ℤ_[p]) x = n • x := by
  apply FormalPointsR.ext
  intro i
  apply PowerSeries.ext
  intro d
  exact coeff_smulR_eq_of_dvd (n : ℤ_[p]) x n i d (by simp)

omit [DiscreteTopology k] in
theorem continuous_smulR (x : FormalPointsR Φ) :
    Continuous fun a : ℤ_[p] => (smulR a x).val := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro e
  let d : ℕ := e ()
  have he : e = Finsupp.single () d := by ext; simp [d]
  change Continuous fun a : ℤ_[p] => MvPowerSeries.coeff e ((smulR a x).val i)
  rw [he]
  change Continuous fun a : ℤ_[p] => PowerSeries.coeff d ((smulR a x).val i)
  rw [continuous_iff_continuousAt]
  intro a₀
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hδ : 0 < (p : ℝ) ^ (-(d + 1 : ℤ)) := zpow_pos hp _
  refine (continuousAt_const (y := PowerSeries.coeff d ((smulR a₀ x).val i))).congr ?_
  filter_upwards [Metric.ball_mem_nhds a₀ hδ] with a ha
  rw [Metric.mem_ball, dist_eq_norm_sub] at ha
  have hdvd : (p : ℤ_[p]) ^ (d + 1) ∣ a - a₀ := by
    simpa [Ideal.mem_span_singleton] using
      (PadicInt.norm_le_pow_iff_mem_span_pow (a - a₀) (d + 1)).mp ha.le
  have h0 : (p : ℤ_[p]) ^ (d + 1) ∣ a₀ - (PadicInt.appr a₀ (d + 1) : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec (d + 1) a₀)
  have hsum : (p : ℤ_[p]) ^ (d + 1) ∣ a - (PadicInt.appr a₀ (d + 1) : ℤ_[p]) := by
    simpa [sub_add_sub_cancel] using dvd_add hdvd h0
  change PowerSeries.coeff d ((smulR a₀ x).val i) = PowerSeries.coeff d ((smulR a x).val i)
  rw [coeff_smulR_eq_of_dvd a x (PadicInt.appr a₀ (d + 1)) i d hsum, coeff_smulR]

private lemma continuous_val_add {B : Type*} [TopologicalSpace B] {f g' : B → FormalPointsR Φ}
    (hf : Continuous fun b => (f b).val) (hg : Continuous fun b => (g' b).val) :
    Continuous fun b => (f b + g' b).val := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro e
  let d : ℕ := e ()
  have he : e = Finsupp.single () d := by ext; simp [d]
  change Continuous fun b : B => MvPowerSeries.coeff e ((f b + g' b).val i)
  rw [he]
  change Continuous fun b : B => PowerSeries.coeff d ((f b + g' b).val i)
  rw [continuous_iff_continuousAt]
  intro b₀
  have hnbhd : ∀ᶠ b in nhds b₀,
      ∀ (j : Fin g) (m : Fin (d + 1)),
        PowerSeries.coeff m.1 ((f b).val j) = PowerSeries.coeff m.1 ((f b₀).val j) ∧
        PowerSeries.coeff m.1 ((g' b).val j) = PowerSeries.coeff m.1 ((g' b₀).val j) := by
    rw [Filter.eventually_all]
    intro j
    rw [Filter.eventually_all]
    intro m
    have h1 : ∀ᶠ b in nhds b₀,
        PowerSeries.coeff m.1 ((f b).val j) = PowerSeries.coeff m.1 ((f b₀).val j) := by
      have hcont : Continuous fun b : B => PowerSeries.coeff m.1 ((f b).val j) :=
        (continuous_apply (Finsupp.single () m.1)).comp ((continuous_apply j).comp hf)
      exact hcont.continuousAt.preimage_mem_nhds
        ((isOpen_discrete {PowerSeries.coeff m.1 ((f b₀).val j)}).mem_nhds rfl)
    have h2 : ∀ᶠ b in nhds b₀,
        PowerSeries.coeff m.1 ((g' b).val j) = PowerSeries.coeff m.1 ((g' b₀).val j) := by
      have hcont : Continuous fun b : B => PowerSeries.coeff m.1 ((g' b).val j) :=
        (continuous_apply (Finsupp.single () m.1)).comp ((continuous_apply j).comp hg)
      exact hcont.continuousAt.preimage_mem_nhds
        ((isOpen_discrete {PowerSeries.coeff m.1 ((g' b₀).val j)}).mem_nhds rfl)
    exact h1.and h2
  refine (continuousAt_const (y := PowerSeries.coeff d ((f b₀ + g' b₀).val i))).congr ?_
  filter_upwards [hnbhd] with b hb
  symm
  have h1 := Φ.coeff_subst_F_congr (f b).zero_const (g' b).zero_const (g' b₀).zero_const (n := d)
    (fun j m hm => (hb j ⟨m, Nat.lt_succ_of_lt hm⟩).2) i
  have hgd : PowerSeries.coeff d ((g' b).val i) = PowerSeries.coeff d ((g' b₀).val i) :=
    (hb i ⟨d, Nat.lt_succ_self d⟩).2
  rw [hgd, sub_left_inj] at h1
  have h2 := Φ.coeff_subst_F_congr (g' b₀).zero_const (f b).zero_const (f b₀).zero_const (n := d)
    (fun j m hm => (hb j ⟨m, Nat.lt_succ_of_lt hm⟩).1) i
  have hfd : PowerSeries.coeff d ((f b).val i) = PowerSeries.coeff d ((f b₀).val i) :=
    (hb i ⟨d, Nat.lt_succ_self d⟩).1
  rw [hfd, sub_left_inj] at h2
  have hcomm1 : MvPowerSeries.subst (Sum.elim (f b).val (g' b₀).val) (Φ.F i) =
      MvPowerSeries.subst (Sum.elim (g' b₀).val (f b).val) (Φ.F i) :=
    congrArg (fun z : FormalPointsR Φ => z.val i) (add_comm (f b) (g' b₀))
  have hcomm2 : MvPowerSeries.subst (Sum.elim (f b₀).val (g' b₀).val) (Φ.F i) =
      MvPowerSeries.subst (Sum.elim (g' b₀).val (f b₀).val) (Φ.F i) :=
    congrArg (fun z : FormalPointsR Φ => z.val i) (add_comm (f b₀) (g' b₀))
  change PowerSeries.coeff d (MvPowerSeries.subst (Sum.elim (f b).val (g' b).val) (Φ.F i)) =
    PowerSeries.coeff d (MvPowerSeries.subst (Sum.elim (f b₀).val (g' b₀).val) (Φ.F i))
  rw [h1, hcomm1, h2, ← hcomm2]

/-- Definition-support lemma: the six `Module ℤ_[p]` laws for `smulR` on `FormalPointsR Φ`. -/
theorem instModulePadicIntR_laws :
    (∀ x : FormalPointsR Φ, smulR (p := p) 1 x = x) ∧
    (∀ x : FormalPointsR Φ, smulR (p := p) 0 x = 0) ∧
    (∀ a : ℤ_[p], smulR (p := p) a (0 : FormalPointsR Φ) = 0) ∧
    (∀ (a : ℤ_[p]) (x y : FormalPointsR Φ), smulR (p := p) a (x + y) = smulR a x + smulR a y) ∧
    (∀ (a b : ℤ_[p]) (x : FormalPointsR Φ), smulR (p := p) (a + b) x = smulR a x + smulR b x) ∧
    (∀ (a b : ℤ_[p]) (x : FormalPointsR Φ), smulR (p := p) (a * b) x = smulR a (smulR b x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simpa using smulR_natCast (p := p) 1 x
  · intro x; simpa using smulR_natCast (p := p) 0 x
  · intro a
    apply FormalPointsR.ext; intro i; apply PowerSeries.ext; intro d
    simp [smulR]
  · intro a x y
    have h1 := continuous_smulR (p := p) (x + y)
    have h2 := continuous_val_add (continuous_smulR (p := p) x) (continuous_smulR (p := p) y)
    have heq := PadicInt.denseRange_natCast.equalizer h1 h2 (by
      funext n
      simp only [Function.comp_apply, smulR_natCast, smul_add])
    exact FormalPointsR.ext (congrFun (congrFun heq a))
  · intro a b x
    have hnat : ∀ (a : ℤ_[p]) (n : ℕ), smulR (a + (n : ℤ_[p])) x = smulR a x + n • x := by
      intro a n
      have h1 : Continuous fun t : ℤ_[p] => (smulR (t + (n : ℤ_[p])) x).val :=
        (continuous_smulR (p := p) x).comp (continuous_id.add continuous_const)
      have h2 : Continuous fun t : ℤ_[p] => (smulR t x + n • x).val :=
        continuous_val_add (f := fun t => smulR t x) (g' := fun _ => n • x)
          (continuous_smulR (p := p) x) continuous_const
      have heq := PadicInt.denseRange_natCast.equalizer h1 h2 (by
        funext m
        simp only [Function.comp_apply, ← Nat.cast_add, smulR_natCast, add_nsmul])
      exact FormalPointsR.ext (congrFun (congrFun heq a))
    have h1 : Continuous fun t : ℤ_[p] => (smulR (a + t) x).val :=
      (continuous_smulR (p := p) x).comp (continuous_const.add continuous_id)
    have h2 : Continuous fun t : ℤ_[p] => (smulR a x + smulR t x).val :=
      continuous_val_add (f := fun _ => smulR a x) (g' := fun t => smulR t x)
        continuous_const (continuous_smulR (p := p) x)
    have heq := PadicInt.denseRange_natCast.equalizer h1 h2 (by
      funext n
      simp only [Function.comp_apply, smulR_natCast]
      exact congrArg FormalPointsR.val (hnat a n))
    exact FormalPointsR.ext (congrFun (congrFun heq b))
  · intro a b x
    apply FormalPointsR.ext
    intro i
    apply PowerSeries.ext
    intro d
    let m := PadicInt.appr a (d + 1)
    let n := PadicInt.appr b (d + 1)
    have ha : (p : ℤ_[p]) ^ (d + 1) ∣ a - (m : ℤ_[p]) :=
      Ideal.mem_span_singleton.mp (PadicInt.appr_spec (d + 1) a)
    have hb : (p : ℤ_[p]) ^ (d + 1) ∣ b - (n : ℤ_[p]) :=
      Ideal.mem_span_singleton.mp (PadicInt.appr_spec (d + 1) b)
    have hab : (p : ℤ_[p]) ^ (d + 1) ∣ a * b - ((m * n : ℕ) : ℤ_[p]) := by
      have hdecomp : a * b - ((m * n : ℕ) : ℤ_[p]) =
          (a - (m : ℤ_[p])) * b + (m : ℤ_[p]) * (b - (n : ℤ_[p])) := by push_cast; ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb _)
    rw [coeff_smulR_eq_of_dvd (a * b) x (m * n) i d hab, coeff_smulR]
    have hagree : ∀ (r : ℕ) (y z : FormalPointsR Φ),
        (∀ j, ∀ t < d + 1, PowerSeries.coeff t (y.val j) = PowerSeries.coeff t (z.val j)) →
        ∀ j, ∀ t < d + 1, PowerSeries.coeff t ((r • y).val j) = PowerSeries.coeff t ((r • z).val j) := by
      intro r y z hyz
      induction r with
      | zero => intro j t _; simp
      | succ r ih =>
        intro j t ht
        rw [succ_nsmul, succ_nsmul]
        have h1 := Φ.coeff_subst_F_congr (r • y).zero_const y.zero_const z.zero_const (n := t)
          (fun s l hl => hyz s l (lt_trans hl ht)) j
        rw [hyz j t ht, sub_left_inj] at h1
        have h2 := Φ.coeff_subst_F_congr z.zero_const (r • y).zero_const (r • z).zero_const (n := t)
          (fun s l hl => ih s l (lt_trans hl ht)) j
        rw [ih j t ht, sub_left_inj] at h2
        have hc1 : MvPowerSeries.subst (Sum.elim (r • y).val z.val) (Φ.F j) =
            MvPowerSeries.subst (Sum.elim z.val (r • y).val) (Φ.F j) :=
          congrArg (fun u : FormalPointsR Φ => u.val j) (add_comm (r • y) z)
        have hc2 : MvPowerSeries.subst (Sum.elim (r • z).val z.val) (Φ.F j) =
            MvPowerSeries.subst (Sum.elim z.val (r • z).val) (Φ.F j) :=
          congrArg (fun u : FormalPointsR Φ => u.val j) (add_comm (r • z) z)
        change PowerSeries.coeff t (MvPowerSeries.subst (Sum.elim (r • y).val y.val) (Φ.F j)) =
          PowerSeries.coeff t (MvPowerSeries.subst (Sum.elim (r • z).val z.val) (Φ.F j))
        rw [h1, hc1, h2, ← hc2]
    have hbx : ∀ j, ∀ t < d + 1,
        PowerSeries.coeff t ((smulR b x).val j) = PowerSeries.coeff t ((n • x).val j) := by
      intro j t ht
      exact coeff_smulR_eq_of_dvd b x n j t
        (dvd_trans (pow_dvd_pow (p : ℤ_[p]) ht) hb)
    rw [mul_comm m n, mul_nsmul]
    exact (hagree m (smulR b x) (n • x) hbx i d (Nat.lt_succ_self d)).symm

/-- Every `ℤ_[p]`-module law on `FormalPointsR Φ` follows directly from `smulR` (unconditionally). -/
noncomputable instance instModulePadicIntR : Module ℤ_[p] (FormalPointsR Φ) where
  smul := smulR
  one_smul := (instModulePadicIntR_laws (p := p) (Φ := Φ)).1
  zero_smul := (instModulePadicIntR_laws (p := p) (Φ := Φ)).2.1
  smul_zero := (instModulePadicIntR_laws (p := p) (Φ := Φ)).2.2.1
  smul_add := (instModulePadicIntR_laws (p := p) (Φ := Φ)).2.2.2.1
  add_smul := (instModulePadicIntR_laws (p := p) (Φ := Φ)).2.2.2.2.1
  mul_smul := (instModulePadicIntR_laws (p := p) (Φ := Φ)).2.2.2.2.2

theorem frobR_smul [Fintype k] (a : ℤ_[p]) (x : FormalPointsR Φ) :
    FormalPointsR.frobR Φ (a • x) = a • FormalPointsR.frobR Φ x := by
  have h1 : Continuous fun t : ℤ_[p] => (FormalPointsR.frobR Φ (t • x)).val := by
    apply continuous_pi
    intro i
    change Continuous fun t : ℤ_[p] => ((smulR t x).val i) ^ Fintype.card k
    exact ((continuous_apply i).comp (continuous_smulR (p := p) x)).pow (Fintype.card k)
  have h2 : Continuous fun t : ℤ_[p] => (t • FormalPointsR.frobR Φ x).val :=
    continuous_smulR (p := p) (FormalPointsR.frobR Φ x)
  have heq := PadicInt.denseRange_natCast.equalizer h1 h2 (by
    funext n
    simp only [Function.comp_apply]
    change (FormalPointsR.frobR Φ (smulR (n : ℤ_[p]) x)).val =
      (smulR (n : ℤ_[p]) (FormalPointsR.frobR Φ x)).val
    rw [smulR_natCast, smulR_natCast, map_nsmul])
  exact FormalPointsR.ext (congrFun (congrFun heq a))

private lemma frobR_iter_smul [Fintype k] (n : ℕ) (a : ℤ_[p]) (x : FormalPointsR Φ) :
    (⇑(FormalPointsR.frobR Φ))^[n] (a • x) = a • (⇑(FormalPointsR.frobR Φ))^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, frobR_smul, Function.iterate_succ_apply']

omit [TopologicalSpace k] [DiscreteTopology k] in
private lemma frobR_iter_add' [Fintype k] (n : ℕ) (x y : FormalPointsR Φ) :
    (⇑(FormalPointsR.frobR Φ))^[n] (x + y) =
      (⇑(FormalPointsR.frobR Φ))^[n] x + (⇑(FormalPointsR.frobR Φ))^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- Definition-support lemma: `ℤ_[p]`-scalar multiplication respects `frobSetoid Φ`. -/
theorem smulInf_wd [Fintype k] (a : ℤ_[p]) :
    ∀ x y : ℕ × FormalPointsR Φ, frobRel Φ x y →
      FormalPointsInf.mk x.1 (a • x.2) = FormalPointsInf.mk y.1 (a • y.2) := by
  rintro ⟨n, x⟩ ⟨m, y⟩ h
  change (⇑(FormalPointsR.frobR Φ))^[m] x = (⇑(FormalPointsR.frobR Φ))^[n] y at h
  rw [FormalPointsInf.mk_eq_iff, frobR_iter_smul, frobR_iter_smul, h]

/-- Underlying `ℤ_[p]`-scalar multiplication on `𝒫(R_∞)`. -/
noncomputable def smulInf [Fintype k] (a : ℤ_[p]) : FormalPointsInf Φ → FormalPointsInf Φ :=
  Quotient.lift (fun p' => FormalPointsInf.mk p'.1 (a • p'.2)) (smulInf_wd (p := p) (Φ := Φ) a)

/-- Definition-support lemma: the six `Module ℤ_[p]` laws for `smulInf` on `FormalPointsInf Φ`. -/
theorem instModulePadicIntInf_laws [Fintype k] :
    (∀ x : FormalPointsInf Φ, smulInf (p := p) 1 x = x) ∧
    (∀ (r s : ℤ_[p]) (x : FormalPointsInf Φ), smulInf (p := p) (r * s) x = smulInf r (smulInf s x)) ∧
    (∀ r : ℤ_[p], smulInf (p := p) r (0 : FormalPointsInf Φ) = 0) ∧
    (∀ (r : ℤ_[p]) (x y : FormalPointsInf Φ), smulInf (p := p) r (x + y) = smulInf r x + smulInf r y) ∧
    (∀ (r s : ℤ_[p]) (x : FormalPointsInf Φ), smulInf (p := p) (r + s) x = smulInf r x + smulInf s x) ∧
    (∀ x : FormalPointsInf Φ, smulInf (p := p) 0 x = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    induction x using Quotient.ind with | _ a =>
    change FormalPointsInf.mk a.1 ((1 : ℤ_[p]) • a.2) = FormalPointsInf.mk a.1 a.2
    rw [one_smul]
  · intro r s x
    induction x using Quotient.ind with | _ a =>
    change FormalPointsInf.mk a.1 ((r * s) • a.2) = FormalPointsInf.mk a.1 (r • (s • a.2))
    rw [mul_smul]
  · intro r
    change FormalPointsInf.mk 0 (r • (0 : FormalPointsR Φ)) = FormalPointsInf.mk 0 0
    rw [smul_zero]
  · intro r x y
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    change FormalPointsInf.mk (a.1 + b.1) (r • _) = FormalPointsInf.mk (a.1 + b.1) _
    rw [smul_add, frobR_iter_smul, frobR_iter_smul]
  · intro r s x
    induction x using Quotient.ind with | _ a =>
    rcases a with ⟨n, x⟩
    change FormalPointsInf.mk n ((r + s) • x) =
      FormalPointsInf.mk (n + n) ((⇑(FormalPointsR.frobR Φ))^[n] (r • x) +
        (⇑(FormalPointsR.frobR Φ))^[n] (s • x))
    rw [FormalPointsInf.mk_eq_iff, frobR_iter_add', add_smul, frobR_iter_add',
      Function.iterate_add_apply, Function.iterate_add_apply]
  · intro x
    induction x using Quotient.ind with | _ a =>
    change FormalPointsInf.mk a.1 ((0 : ℤ_[p]) • a.2) = FormalPointsInf.mk 0 0
    rw [zero_smul, FormalPointsInf.mk_eq_iff]
    have h0 : ∀ m, (⇑(FormalPointsR.frobR Φ))^[m] (0 : FormalPointsR Φ) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [Function.iterate_zero_apply, h0]

/-- Extension of the `ℤ_[p]`-module structure to `𝒫(R_∞) = FormalPointsInf Φ`. -/
noncomputable instance instModulePadicIntInf [Fintype k] : Module ℤ_[p] (FormalPointsInf Φ) where
  smul := smulInf (p := p)
  one_smul := (instModulePadicIntInf_laws (p := p) (Φ := Φ)).1
  mul_smul := (instModulePadicIntInf_laws (p := p) (Φ := Φ)).2.1
  smul_zero := (instModulePadicIntInf_laws (p := p) (Φ := Φ)).2.2.1
  smul_add := (instModulePadicIntInf_laws (p := p) (Φ := Φ)).2.2.2.1
  add_smul := (instModulePadicIntInf_laws (p := p) (Φ := Φ)).2.2.2.2.1
  zero_smul := (instModulePadicIntInf_laws (p := p) (Φ := Φ)).2.2.2.2.2

/-- `𝒫(R)` as a `ℤ_[p]`-submodule of `𝒫(R_∞)`. -/
noncomputable def FormalPointsInf.PR [Fintype k] (Φ : FormalGroupLaw k (Fin g)) :
    Submodule ℤ_[p] (FormalPointsInf Φ) where
  carrier := (FormalPointsInf.ofR (Φ := Φ)).range
  add_mem' := (FormalPointsInf.ofR (Φ := Φ)).range.add_mem'
  zero_mem' := (FormalPointsInf.ofR (Φ := Φ)).range.zero_mem'
  smul_mem' a _ hx := Exists.elim hx fun z hz => ⟨a • z, congrArg (a • ·) hz⟩

end PadicModule

/-! ## 4. Local field embeddings, formal evaluation, and `ConstantFormalChart` -/

section LocalField

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k] [CharP k p]

/-- `K̄ = AlgebraicClosure (k((t)))`. -/
abbrev LocalKbar : Type := AlgebraicClosure (LaurentSeries k)

instance instCharPLaurentSeries : CharP (LaurentSeries k) p :=
  charP_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective p

instance instCharPLocalKbar : CharP (LocalKbar k) p :=
  charP_of_injective_algebraMap (algebraMap (LaurentSeries k) (LocalKbar k)).injective p

instance instPerfectRingLocalKbar : PerfectRing (LocalKbar k) p :=
  PerfectField.toPerfectRing p

/-- `ZMod p`-algebra structure on `k` (via `ZMod.castHom`). -/
@[instance_reducible] noncomputable def zmodAlg : Algebra (ZMod p) k :=
  RingHom.toAlgebra (ZMod.castHom dvd_rfl k)

/-- Exponent `d` with `Fintype.card k = p ^ d`: literally `Module.finrank (ZMod p) k`. -/
noncomputable def cardExp : ℕ :=
  letI := zmodAlg p k
  Module.finrank (ZMod p) k

/-- The `q`-Frobenius automorphism `x ↦ x ^ q` on `K̄ = AlgebraicClosure (k((t)))`. -/
noncomputable def frobQ : LocalKbar k ≃+* LocalKbar k :=
  (frobeniusEquiv (LocalKbar k) p) ^ cardExp p k

/-- Level-`n` embedding `k((t)) ↪ K̄`, sending `t ↦ t^{1/q^n}` and fixing `k`. -/
noncomputable def ιK (n : ℕ) : LaurentSeries k →+* LocalKbar k :=
  ((frobQ p k).symm ^ n : LocalKbar k ≃+* LocalKbar k).toRingHom.comp
    (algebraMap (LaurentSeries k) (LocalKbar k))

/-- Level-`n` embedding `k[[t]] ↪ K̄`, sending `t ↦ t^{1/q^n}` and fixing `k`. -/
noncomputable def ιR (n : ℕ) : PowerSeries k →+* LocalKbar k :=
  (ιK p k n).comp (algebraMap (PowerSeries k) (LaurentSeries k))

end LocalField

section PackSeries

variable {k : Type} [CommRing k] {g : ℕ}

/-- The `i`-th `t`-coefficient of `f ∈ (k[[t]])[[Z_1, ..., Z_g]]`, as a series in `k[[Z_1, ..., Z_g]]`. -/
noncomputable def mvCoeff (f : MvPowerSeries (Fin g) (PowerSeries k)) (i : ℕ) :
    MvPowerSeries (Fin g) k :=
  fun α => PowerSeries.coeff i (MvPowerSeries.coeff α f)

/-- Definition-support lemma: `f ↦ PowerSeries.mk (mvCoeff f)` is a ring homomorphism. -/
theorem mvToPs_laws :
    PowerSeries.mk (mvCoeff (0 : MvPowerSeries (Fin g) (PowerSeries k))) = 0 ∧
    PowerSeries.mk (mvCoeff (1 : MvPowerSeries (Fin g) (PowerSeries k))) = 1 ∧
    (∀ f₁ f₂ : MvPowerSeries (Fin g) (PowerSeries k),
      PowerSeries.mk (mvCoeff (f₁ + f₂)) =
        PowerSeries.mk (mvCoeff f₁) + PowerSeries.mk (mvCoeff f₂)) ∧
    (∀ f₁ f₂ : MvPowerSeries (Fin g) (PowerSeries k),
      PowerSeries.mk (mvCoeff (f₁ * f₂)) =
        PowerSeries.mk (mvCoeff f₁) * PowerSeries.mk (mvCoeff f₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply PowerSeries.ext; intro i; ext α
    rw [PowerSeries.coeff_mk]; change PowerSeries.coeff i (MvPowerSeries.coeff α 0) = _
    simp
  · apply PowerSeries.ext; intro i; ext α
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    change PowerSeries.coeff i (MvPowerSeries.coeff α 1) = _
    rw [MvPowerSeries.coeff_one]
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), MvPowerSeries.coeff_one]
      split_ifs <;> simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hi), map_zero]
      split_ifs <;> simp [PowerSeries.coeff_one, hi]
  · intro f₁ f₂
    apply PowerSeries.ext; intro i; ext α
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    change PowerSeries.coeff i (MvPowerSeries.coeff α (f₁ + f₂)) = _
    rw [map_add, map_add]; rfl
  · intro f₁ f₂
    apply PowerSeries.ext; intro i; ext α
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    change PowerSeries.coeff i (MvPowerSeries.coeff α (f₁ * f₂)) = _
    rw [MvPowerSeries.coeff_mul, map_sum, map_sum]
    have h1 : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal α,
        PowerSeries.coeff i (MvPowerSeries.coeff q.1 f₁ * MvPowerSeries.coeff q.2 f₂) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
          PowerSeries.coeff p.1 (MvPowerSeries.coeff q.1 f₁) *
            PowerSeries.coeff p.2 (MvPowerSeries.coeff q.2 f₂) := fun q _ =>
      PowerSeries.coeff_mul i _ _
    have h2 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        MvPowerSeries.coeff α
          (PowerSeries.coeff p.1 (PowerSeries.mk (mvCoeff f₁)) *
           PowerSeries.coeff p.2 (PowerSeries.mk (mvCoeff f₂))) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal α,
          PowerSeries.coeff p.1 (MvPowerSeries.coeff q.1 f₁) *
            PowerSeries.coeff p.2 (MvPowerSeries.coeff q.2 f₂) := fun p _ => by
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, MvPowerSeries.coeff_mul]
      rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- Convert `f ∈ (k[[t]])[[Z_1, ..., Z_g]]` into `k[[Z_1, ..., Z_g]][[t]]`. -/
noncomputable def mvToPs :
    MvPowerSeries (Fin g) (PowerSeries k) →+* PowerSeries (MvPowerSeries (Fin g) k) where
  toFun f := PowerSeries.mk (mvCoeff f)
  map_zero' := (mvToPs_laws (k := k) (g := g)).1
  map_one' := (mvToPs_laws (k := k) (g := g)).2.1
  map_add' := (mvToPs_laws (k := k) (g := g)).2.2.1
  map_mul' := (mvToPs_laws (k := k) (g := g)).2.2.2

/-- Ring homomorphism `k[[t]][[Z_1, ..., Z_g]] →+* k[[t, Z_1, ..., Z_g]]`. -/
noncomputable def packRingHom :
    MvPowerSeries (Fin g) (PowerSeries k) →+* MvPowerSeries (Fin (g + 1)) k :=
  ((MvPowerSeries.finSuccEquiv k g).symm.toRingHom).comp (mvToPs (k := k) (g := g))

end PackSeries

section EvalAndChart

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
variable [TopologicalSpace k] [DiscreteTopology k] {g : ℕ} {Φ : FormalGroupLaw k (Fin g)}

/-- Underlying function of level-`n` formal evaluation `A → K̄`. -/
noncomputable def evalAtLevelFun {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (n : ℕ) (x : FormalPointsInf Φ) (a : A) : LocalKbar k :=
  ιR p k n (MvPowerSeries.subst
    (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ n)) (FormalPointsInf.levCoord n x))
    (packRingHom (θ a)))

omit [TopologicalSpace k] [DiscreteTopology k] in
private lemma ofR_injective_aux : Function.Injective (FormalPointsInf.ofR (Φ := Φ)) := by
  intro x y h
  change FormalPointsInf.mk 0 x = FormalPointsInf.mk 0 y at h
  exact FormalPointsInf.mk_eq_iff.mp h

omit [TopologicalSpace k] [DiscreteTopology k] in
private lemma coord_ofR_aux (z : FormalPointsR Φ) : FormalPointsInf.coord (FormalPointsInf.ofR z) = z.val := by
  classical
  have h : FormalPointsInf.ofR z ∈ (FormalPointsInf.ofR (Φ := Φ)).range := ⟨z, rfl⟩
  simp only [FormalPointsInf.coord, h, ↓reduceDIte]
  have heq : h.choose = z := ofR_injective_aux h.choose_spec
  rw [heq]

omit [TopologicalSpace k] [DiscreteTopology k] in
private lemma card_eq_pow_cardExp_aux : Fintype.card k = p ^ cardExp p k := by
  let _ := zmodAlg p k
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := k)
  rw [ZMod.card] at h
  exact h

omit [TopologicalSpace k] [DiscreteTopology k] in
private lemma frobQ_apply_aux (x : LocalKbar k) : frobQ p k x = x ^ Fintype.card k := by
  unfold frobQ
  rw [← iterateFrobeniusEquiv_eq_pow, card_eq_pow_cardExp_aux (p := p) (k := k)]
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] in
private lemma pow_frobQ_symm_aux (x : LocalKbar k) : ((frobQ p k).symm x) ^ Fintype.card k = x := by
  rw [← frobQ_apply_aux (p := p) (k := k)]
  exact (frobQ p k).apply_symm_apply x

omit [TopologicalSpace k] [DiscreteTopology k] in
private lemma ιR_succ_pow_aux (n : ℕ) (f : PowerSeries k) :
    ιR p k (n + 1) (f ^ Fintype.card k) = ιR p k n f := by
  unfold ιR ιK
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_pow]
  rw [pow_succ']
  exact pow_frobQ_symm_aux (p := p) (k := k) _

omit [TopologicalSpace k] [DiscreteTopology k] in
private lemma ιR_pow_q_pow_aux (n : ℕ) (f : PowerSeries k) :
    ιR p k n (f ^ (Fintype.card k ^ n)) = algebraMap (PowerSeries k) (LocalKbar k) f := by
  induction n with
  | zero =>
    unfold ιR ιK
    simp [IsScalarTower.algebraMap_apply (PowerSeries k) (LaurentSeries k) (LocalKbar k)]
  | succ n ih =>
    rw [pow_succ, pow_mul, ιR_succ_pow_aux, ih]

omit [TopologicalSpace k] [DiscreteTopology k] in
private lemma expand_card_pow_aux (m : ℕ) (f : PowerSeries k) :
    PowerSeries.expand (Fintype.card k ^ m) (pow_ne_zero m Fintype.card_ne_zero) f =
      f ^ (Fintype.card k ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : PowerSeries.expand (Fintype.card k ^ (m + 1))
        (pow_ne_zero (m + 1) Fintype.card_ne_zero) f =
        PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero
          (PowerSeries.expand (Fintype.card k ^ m) (pow_ne_zero m Fintype.card_ne_zero) f) := by
      apply PowerSeries.ext
      intro d
      by_cases hq : Fintype.card k ∣ d
      · obtain ⟨r, rfl⟩ := hq
        rw [PowerSeries.coeff_expand_mul]
        by_cases hqm : Fintype.card k ^ m ∣ r
        · obtain ⟨s, rfl⟩ := hqm
          rw [PowerSeries.coeff_expand_mul]
          have heq : Fintype.card k * (Fintype.card k ^ m * s) = Fintype.card k ^ (m + 1) * s := by
            rw [pow_succ', mul_assoc]
          rw [heq, PowerSeries.coeff_expand_mul]
        · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hqm]
          have hnd : ¬ Fintype.card k ^ (m + 1) ∣ Fintype.card k * r := by
            intro ⟨s, hs⟩
            apply hqm
            refine ⟨s, Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := k)) ?_⟩
            simpa [pow_succ', mul_assoc] using hs
          rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hnd]
      · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hq]
        have hnd : ¬ Fintype.card k ^ (m + 1) ∣ d := fun ⟨s, hs⟩ =>
          hq ⟨Fintype.card k ^ m * s, by simpa [pow_succ', mul_assoc] using hs⟩
        rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hnd]
    rw [hmul, ih, FiniteField.PowerSeries.expand_card, ← pow_mul, pow_succ]

/-- Definition-support lemma: `evalAtLevelFun` is a `PowerSeries k`-algebra homomorphism for
every admissible level `n` with `F^n x ∈ 𝒫(R)`. -/
theorem evalAtLevel_laws {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (n : ℕ) (x : FormalPointsInf Φ)
    (hx : (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[n] x ∈ FormalPointsInf.PR Φ) :
    evalAtLevelFun (p := p) θ n x 1 = 1 ∧
    (∀ a b : A, evalAtLevelFun (p := p) θ n x (a * b) =
      evalAtLevelFun (p := p) θ n x a * evalAtLevelFun (p := p) θ n x b) ∧
    evalAtLevelFun (p := p) θ n x 0 = 0 ∧
    (∀ a b : A, evalAtLevelFun (p := p) θ n x (a + b) =
      evalAtLevelFun (p := p) θ n x a + evalAtLevelFun (p := p) θ n x b) ∧
    (∀ s : PowerSeries k, evalAtLevelFun (p := p) θ n x (algebraMap (PowerSeries k) A s) =
      algebraMap (PowerSeries k) (LocalKbar k) s) := by
  have hz : ∀ i, PowerSeries.constantCoeff (FormalPointsInf.levCoord n x i) = 0 := by
    intro i
    obtain ⟨z, hz⟩ := hx
    change PowerSeries.constantCoeff (FormalPointsInf.coord ((⇑FormalPointsInf.frobInf)^[n] x) i) = 0
    rw [← hz, coord_ofR_aux]
    exact z.zero_const i
  have hu : PowerSeries.constantCoeff (PowerSeries.X ^ (Fintype.card k ^ n) : PowerSeries k) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (pow_ne_zero n Fintype.card_ne_zero)]
  have hsub : MvPowerSeries.HasSubst
      (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ n))
        (FormalPointsInf.levCoord n x) : Fin (g + 1) → PowerSeries k) :=
    FormalGroupLaw.hasSubst_ps (OrdinaryML.Chart.cons_zero hu hz)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold evalAtLevelFun
    rw [map_one, map_one, ← MvPowerSeries.substAlgHom_apply hsub, map_one, map_one]
  · intro a b
    unfold evalAtLevelFun
    rw [map_mul, map_mul, ← MvPowerSeries.substAlgHom_apply hsub, map_mul, map_mul,
      MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply]
  · unfold evalAtLevelFun
    rw [map_zero, map_zero, ← MvPowerSeries.substAlgHom_apply hsub, map_zero, map_zero]
  · intro a b
    unfold evalAtLevelFun
    rw [map_add, map_add, ← MvPowerSeries.substAlgHom_apply hsub, map_add, map_add,
      MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply]
  · intro s
    unfold evalAtLevelFun
    rw [θ.commutes s]
    have hsplit : MvPowerSeries.subst
        (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ n)) (FormalPointsInf.levCoord n x) :
          Fin (g + 1) → PowerSeries k)
        (packRingHom (MvPowerSeries.C s)) =
        PowerSeries.expand (Fintype.card k ^ n) (pow_ne_zero n Fintype.card_ne_zero) s := by
      rw [OrdinaryML.Chart.subst_split (packRingHom (MvPowerSeries.C s)) hu hz]
      apply PowerSeries.ext
      intro d
      simp only [OrdinaryML.evalAt, PowerSeries.coeff_mk]
      have hsc : ∀ i : ℕ, PowerSeries.coeff i (MvPowerSeries.finSuccEquiv k g (packRingHom (MvPowerSeries.C s))) =
          MvPowerSeries.C (PowerSeries.coeff i s) := fun i => by
        rw [packRingHom, RingHom.comp_apply]
        have happ : (MvPowerSeries.finSuccEquiv k g)
            ((MvPowerSeries.finSuccEquiv k g).symm.toRingHom (mvToPs (MvPowerSeries.C s))) =
            mvToPs (MvPowerSeries.C s) :=
          (MvPowerSeries.finSuccEquiv k g).apply_symm_apply (mvToPs (MvPowerSeries.C s))
        rw [happ]
        ext α
        change MvPowerSeries.coeff α (PowerSeries.coeff i (PowerSeries.mk (mvCoeff (MvPowerSeries.C s)))) =
          MvPowerSeries.coeff α (MvPowerSeries.C (PowerSeries.coeff i s))
        rw [PowerSeries.coeff_mk]
        change PowerSeries.coeff i (MvPowerSeries.coeff α (MvPowerSeries.C s)) = _
        rw [MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
        split_ifs <;> simp
      simp_rw [hsc]
      have hsubz : ∀ i : ℕ, MvPowerSeries.subst (FormalPointsInf.levCoord n x)
          (MvPowerSeries.C (PowerSeries.coeff i s)) =
          PowerSeries.C (PowerSeries.coeff i s) := fun i => by
        have hs := FormalGroupLaw.hasSubst_ps hz
        rw [← MvPowerSeries.substAlgHom_apply hs]
        exact AlgHom.commutes (MvPowerSeries.substAlgHom hs) (PowerSeries.coeff i s)
      simp_rw [hsubz]
      let m := Fintype.card k ^ n
      have hm : m ≠ 0 := pow_ne_zero n Fintype.card_ne_zero
      have hcoeff : ∀ i : ℕ, PowerSeries.coeff d
          ((PowerSeries.X ^ (Fintype.card k ^ n)) ^ i * PowerSeries.C (PowerSeries.coeff i s)) =
          if m * i = d then PowerSeries.coeff i s else 0 := fun i => by
        rw [← pow_mul, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        by_cases h : m * i = d
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h.symm hn),
            ite_eq_left_iff.mpr (fun hn => absurd h hn), mul_one]
        · rw [ite_eq_right_iff.mpr (fun he => absurd he.symm h),
            ite_eq_right_iff.mpr (fun he => absurd he h), mul_zero]
      simp_rw [hcoeff]
      by_cases hdvd : m ∣ d
      · obtain ⟨r, rfl⟩ := hdvd
        rw [PowerSeries.coeff_expand_mul]
        have hrm : r < m * r + 1 := by
          have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
          nlinarith
        rw [Finset.sum_eq_single r]
        · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        · intro i _ hir
          have hne : m * i ≠ m * r := fun he => hir (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) he)
          exact ite_eq_right_iff.mpr (fun h => absurd h hne)
        · intro hr; exact absurd (Finset.mem_range.mpr hrm) hr
      · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hdvd]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : m * i ≠ d := fun h => hdvd ⟨i, h.symm⟩
        exact ite_eq_right_iff.mpr (fun h => absurd h hne)
    change ιR p k n (MvPowerSeries.subst
      (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ n)) (FormalPointsInf.levCoord n x))
      (packRingHom (MvPowerSeries.C s))) = algebraMap (PowerSeries k) (LocalKbar k) s
    rw [hsplit, expand_card_pow_aux, ιR_pow_q_pow_aux]

/-- Level-`n` evaluation `A →ₐ[R] K̄` of a formal coordinate hom `θ : A →ₐ[R] R[[Z]]` at `x ∈ 𝒫(R_n)`. -/
noncomputable def evalAtLevel {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (n : ℕ) (x : FormalPointsInf Φ)
    (hx : (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[n] x ∈ FormalPointsInf.PR Φ) :
    A →ₐ[PowerSeries k] LocalKbar k where
  toFun := evalAtLevelFun (p := p) θ n x
  map_one' := (evalAtLevel_laws (p := p) θ n x hx).1
  map_mul' := (evalAtLevel_laws (p := p) θ n x hx).2.1
  map_zero' := (evalAtLevel_laws (p := p) θ n x hx).2.2.1
  map_add' := (evalAtLevel_laws (p := p) θ n x hx).2.2.2.1
  commutes' := (evalAtLevel_laws (p := p) θ n x hx).2.2.2.2

/-- Level-independent evaluation `A →ₐ[R] K̄` at any `x ∈ 𝒫(R_∞)`. -/
noncomputable def evalFormalA {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (x : FormalPointsInf Φ) : A →ₐ[PowerSeries k] LocalKbar k :=
  evalAtLevel (p := p) θ (FormalPointsInf.frobInf_pow_mem_range x).choose x
    (FormalPointsInf.frobInf_pow_mem_range x).choose_spec

/-- Evaluation `K̄ ⊗_R A →ₐ[K̄] K̄` at a formal point `x ∈ 𝒫(R_∞)`. -/
noncomputable def evalFormal {A : Type} [CommRing A] [Algebra (PowerSeries k) A]
    (θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k))
    (x : FormalPointsInf Φ) : (LocalKbar k ⊗[PowerSeries k] A) →ₐ[LocalKbar k] LocalKbar k :=
  let g : (LocalKbar k ⊗[PowerSeries k] A) →ₐ[PowerSeries k] LocalKbar k :=
    Algebra.TensorProduct.lift
      (AlgHom.id (PowerSeries k) (LocalKbar k))
      (evalFormalA (p := p) θ x)
      (fun _ _ => Commute.all _ _)
  { g.toRingHom with
    commutes' := fun c =>
      (Algebra.TensorProduct.lift_tmul (AlgHom.id (PowerSeries k) (LocalKbar k))
        (evalFormalA (p := p) θ x) (fun _ _ => Commute.all _ _) c 1).trans
        ((congrArg (c * ·) (map_one (evalFormalA (p := p) θ x))).trans (mul_one c)) }

/-- Honest constant formal coordinate chart on an affine open neighborhood `Spec A` of the
identity section of a semiabelian scheme `𝒢/R` with generic fiber `G_Kbar` over `K̄` and
constant `g`-dimensional formal group law `Φ` over `k = 𝔽_q`. -/
structure ConstantFormalChart (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k] [CharP k p]
    [TopologicalSpace k] [DiscreteTopology k] {g : ℕ} (Φ : FormalGroupLaw k (Fin g))
    (G_Kbar : SemiabelianVariety (LocalKbar k)) : Type 1 where
  /-- Coordinate ring `A` of an affine open neighborhood `𝒰 = Spec A` of the identity section over `R`. -/
  A : Type
  [instCommRingA : CommRing A]
  [instAlgebraA : Algebra (PowerSeries k) A]
  [instFiniteTypeA : Algebra.FiniteType (PowerSeries k) A]
  /-- Formal completion ring homomorphism `θ : A →ₐ[R] R[[Z_1, ..., Z_g]]` along the identity section. -/
  θ : A →ₐ[PowerSeries k] MvPowerSeries (Fin g) (PowerSeries k)
  /-- Group embedding `𝒫(R_∞) ↪ G_Kbar(K̄)`. -/
  emb : FormalPointsInf Φ →+ SemiabelianVariety.RationalPoints G_Kbar
  emb_injective : Function.Injective emb
  /-- Every closed subvariety `X ⊆ G_Kbar(K̄)` is cut out on the affine neighborhood `𝒰_{K̄}` by an
  ideal `I ⊆ K̄ ⊗_R A`, evaluated on formal points via `evalFormal θ`. -/
  closed_cut_out : ∀ X : Set (SemiabelianVariety.RationalPoints G_Kbar), IsClosed X →
    ∃ I : Ideal (LocalKbar k ⊗[PowerSeries k] A),
      ∀ x : FormalPointsInf Φ, emb x ∈ X ↔ ∀ f ∈ I, evalFormal (p := p) θ x f = 0

attribute [instance] ConstantFormalChart.instCommRingA ConstantFormalChart.instAlgebraA
  ConstantFormalChart.instFiniteTypeA

end EvalAndChart

end FormalGroupSection

end OrdinaryML.Honest
