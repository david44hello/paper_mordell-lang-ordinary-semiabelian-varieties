-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- `AbelianVariety`, `GroupScheme`, `splitTorus`, `IsTorus`, `IsSemiabelian` adapted from
-- `lsernau/abc-lean` (Apache 2.0); `FormalGroupLaw`, `assocLeftFam`, `assocRightFam`
-- adapted from Michael Stoll's `ChabautyColeman.FormalGroupLaw` (Apache 2.0).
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

/-!
# Registry Challenge Statement: Theorem B (`OrdinaryML.Honest.theorem_B_honest`)

The source paper (*Full Mordell–Lang Conjecture Proven in Positive Characteristic for Ordinary
Semiabelian Varieties*, version 3) has two main theorems: Theorem A (global) and Theorem B
(local). This registry entry covers **one of the two main theorems**, namely
**Theorem B** (`OrdinaryML.Honest.theorem_B_honest`), proved unconditionally from Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
Theorem A (and Proposition 6.1) remain in the library as partial global reductions that still
assume algebraic-geometry foundations, published results, and steps of this paper's own proof,
and are not compared here.

Theorem B takes a `ConstantFormalChart C` on an affine open neighborhood `Spec A` of the identity
section of `G_Kbar` over `R = k[[t]]` with formal completion hom `θ : A →ₐ[R] R[[Z_1, ..., Z_g]]`;
the three formal-chart interface fields (`ConstantFormalChart.emb`,
`ConstantFormalChart.emb_injective`, and `ConstantFormalChart.closed_cut_out`) are explicit
parameters of the theorem statement. Fourteen supporting lemmas needed to construct the group,
Frobenius, `ℤ_p`-module, and formal-evaluation definitions appear below with open proofs and are
proved in `OrdinaryML`.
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

section FormalPoints

variable {k : Type} [Field k] {g : ℕ}

/-- `𝒫(R) = { z : Fin g → k[[t]] // ∀ i, constantCoeff (z i) = 0 }` with group law given by `Φ`. -/
structure FormalPointsR (Φ : FormalGroupLaw k (Fin g)) where
  val : Fin g → PowerSeries k
  zero_const : ∀ i, PowerSeries.constantCoeff (val i) = 0

namespace FormalPointsR

variable {Φ : FormalGroupLaw k (Fin g)}

instance : Zero (FormalPointsR Φ) where
  zero := ⟨0, fun _ => map_zero _⟩

/-- Definition-support lemma: substituting formal points with zero constant term into `Φ.F`
has zero constant term. -/
theorem add_zero_const (x y : FormalPointsR Φ) (i : Fin g) :
    PowerSeries.constantCoeff (MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i)) = 0 := by
  sorry

noncomputable instance : Add (FormalPointsR Φ) where
  add x y := ⟨fun i => MvPowerSeries.subst (Sum.elim x.val y.val) (Φ.F i), add_zero_const x y⟩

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

noncomputable instance : Neg (FormalPointsR Φ) where
  neg x := ⟨fun i => PowerSeries.mk (fun n => negCoeff x n i),
    fun i => PowerSeries.constantCoeff_mk (f := fun n => negCoeff x n i)⟩

/-- Definition-support lemma: the five `AddCommGroup` laws on `FormalPointsR Φ`. -/
theorem group_laws :
    (∀ x y z : FormalPointsR Φ, x + y + z = x + (y + z)) ∧
    (∀ x : FormalPointsR Φ, 0 + x = x) ∧
    (∀ x : FormalPointsR Φ, x + 0 = x) ∧
    (∀ x y : FormalPointsR Φ, x + y = y + x) ∧
    (∀ x : FormalPointsR Φ, -x + x = 0) := by
  sorry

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
  sorry

/-- Over `k = 𝔽_q`, raising every coordinate to the `q`-th power is an injective group
endomorphism `F : 𝒫(R) →+ 𝒫(R)`. -/
noncomputable def frobR [Fintype k] (Φ : FormalGroupLaw k (Fin g)) :
    FormalPointsR Φ →+ FormalPointsR Φ where
  toFun := frobRFun Φ
  map_zero' := (frobR_laws Φ).1
  map_add' := (frobR_laws Φ).2

end FormalPointsR

section DirectLimit

variable [Fintype k] (Φ : FormalGroupLaw k (Fin g))

/-- Equivalence relation on `ℕ × 𝒫(R)`: `(n, z) ~ (m, w)` means `F^{-n} z = F^{-m} w`,
i.e., `F^m z = F^n w`. -/
def frobRel (a b : ℕ × FormalPointsR Φ) : Prop :=
  (⇑(FormalPointsR.frobR Φ))^[b.1] a.2 = (⇑(FormalPointsR.frobR Φ))^[a.1] b.2

/-- Definition-support lemma: `frobRel Φ` is an equivalence relation. -/
theorem frobRel_equiv : Equivalence (frobRel Φ) := by
  sorry

def frobSetoid : Setoid (ℕ × FormalPointsR Φ) :=
  ⟨frobRel Φ, frobRel_equiv Φ⟩

/-- Concrete group of formal points `𝒫(R_∞) = ⋃_{n ≥ 0} F^{-n} 𝒫(R)`. -/
def FormalPointsInf : Type := Quotient (frobSetoid Φ)

namespace FormalPointsInf

variable {Φ}

/-- Representative `F^{-n} z` in `𝒫(R_∞)`. -/
def mk (n : ℕ) (z : FormalPointsR Φ) : FormalPointsInf Φ :=
  Quotient.mk (frobSetoid Φ) (n, z)

instance : Zero (FormalPointsInf Φ) := ⟨mk 0 0⟩

/-- Definition-support lemma: addition and negation respect `frobSetoid Φ`. -/
theorem ops_wd :
    (∀ a₁ b₁ a₂ b₂ : ℕ × FormalPointsR Φ, frobRel Φ a₁ a₂ → frobRel Φ b₁ b₂ →
      mk (a₁.1 + b₁.1) ((⇑(FormalPointsR.frobR Φ))^[b₁.1] a₁.2 + (⇑(FormalPointsR.frobR Φ))^[a₁.1] b₁.2) =
      mk (a₂.1 + b₂.1) ((⇑(FormalPointsR.frobR Φ))^[b₂.1] a₂.2 + (⇑(FormalPointsR.frobR Φ))^[a₂.1] b₂.2)) ∧
    (∀ a b : ℕ × FormalPointsR Φ, frobRel Φ a b → mk a.1 (-a.2) = mk b.1 (-b.2)) := by
  sorry

noncomputable instance : Add (FormalPointsInf Φ) where
  add := Quotient.lift₂
    (fun a b => mk (a.1 + b.1) ((⇑(FormalPointsR.frobR Φ))^[b.1] a.2 +
      (⇑(FormalPointsR.frobR Φ))^[a.1] b.2))
    (ops_wd (Φ := Φ)).1

noncomputable instance : Neg (FormalPointsInf Φ) where
  neg := Quotient.lift (fun a => mk a.1 (-a.2)) (ops_wd (Φ := Φ)).2

/-- Definition-support lemma: the five `AddCommGroup` laws on `FormalPointsInf Φ`. -/
theorem group_laws :
    (∀ a b c : FormalPointsInf Φ, a + b + c = a + (b + c)) ∧
    (∀ a : FormalPointsInf Φ, 0 + a = a) ∧
    (∀ a : FormalPointsInf Φ, a + 0 = a) ∧
    (∀ a b : FormalPointsInf Φ, a + b = b + a) ∧
    (∀ a : FormalPointsInf Φ, -a + a = 0) := by
  sorry

noncomputable instance instAddCommGroup : AddCommGroup (FormalPointsInf Φ) where
  add_assoc := (group_laws (Φ := Φ)).1
  zero_add := (group_laws (Φ := Φ)).2.1
  add_zero := (group_laws (Φ := Φ)).2.2.1
  add_comm := (group_laws (Φ := Φ)).2.2.2.1
  neg_add_cancel := (group_laws (Φ := Φ)).2.2.2.2
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Definition-support lemma: well-definedness and homomorphism laws for `ofR` and `frobInf`. -/
theorem ofR_frobInf_laws :
    (∀ x y : FormalPointsR Φ, mk 0 (x + y) = mk 0 x + mk 0 y) ∧
    (∀ a b : ℕ × FormalPointsR Φ, frobRel Φ a b →
      mk a.1 (FormalPointsR.frobR Φ a.2) = mk b.1 (FormalPointsR.frobR Φ b.2)) ∧
    (∀ a b : ℕ × FormalPointsR Φ, frobRel Φ a b → mk (a.1 + 1) a.2 = mk (b.1 + 1) b.2) := by
  sorry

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
  sorry

/-- The Frobenius automorphism `F : 𝒫(R_∞) ≃+ 𝒫(R_∞)`. -/
noncomputable def frobInf : FormalPointsInf Φ ≃+ FormalPointsInf Φ where
  toFun := frobInfToFun
  invFun := frobInfInvFun
  left_inv := (frobInf_equiv_laws (Φ := Φ)).1
  right_inv := (frobInf_equiv_laws (Φ := Φ)).2.1
  map_add' := (frobInf_equiv_laws (Φ := Φ)).2.2

/-- Definition-support lemma: every element of `𝒫(R_∞)` enters `𝒫(R)` under some power of `F`. -/
theorem frobInf_pow_mem_range (x : FormalPointsInf Φ) :
    ∃ n : ℕ, (⇑(frobInf (Φ := Φ)))^[n] x ∈ ofR.range := by
  sorry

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

/-- Definition-support lemma: the six `Module ℤ_[p]` laws for `smulR` on `FormalPointsR Φ`. -/
theorem instModulePadicIntR_laws :
    (∀ x : FormalPointsR Φ, smulR (p := p) 1 x = x) ∧
    (∀ x : FormalPointsR Φ, smulR (p := p) 0 x = 0) ∧
    (∀ a : ℤ_[p], smulR (p := p) a (0 : FormalPointsR Φ) = 0) ∧
    (∀ (a : ℤ_[p]) (x y : FormalPointsR Φ), smulR (p := p) a (x + y) = smulR a x + smulR a y) ∧
    (∀ (a b : ℤ_[p]) (x : FormalPointsR Φ), smulR (p := p) (a + b) x = smulR a x + smulR b x) ∧
    (∀ (a b : ℤ_[p]) (x : FormalPointsR Φ), smulR (p := p) (a * b) x = smulR a (smulR b x)) := by
  sorry

/-- Every `ℤ_[p]`-module law on `FormalPointsR Φ` follows directly from `smulR` (unconditionally). -/
noncomputable instance instModulePadicIntR : Module ℤ_[p] (FormalPointsR Φ) where
  smul := smulR
  one_smul := (instModulePadicIntR_laws (p := p) (Φ := Φ)).1
  zero_smul := (instModulePadicIntR_laws (p := p) (Φ := Φ)).2.1
  smul_zero := (instModulePadicIntR_laws (p := p) (Φ := Φ)).2.2.1
  smul_add := (instModulePadicIntR_laws (p := p) (Φ := Φ)).2.2.2.1
  add_smul := (instModulePadicIntR_laws (p := p) (Φ := Φ)).2.2.2.2.1
  mul_smul := (instModulePadicIntR_laws (p := p) (Φ := Φ)).2.2.2.2.2

/-- Definition-support lemma: `ℤ_[p]`-scalar multiplication respects `frobSetoid Φ`. -/
theorem smulInf_wd [Fintype k] (a : ℤ_[p]) :
    ∀ x y : ℕ × FormalPointsR Φ, frobRel Φ x y →
      FormalPointsInf.mk x.1 (a • x.2) = FormalPointsInf.mk y.1 (a • y.2) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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

/-! ## 5. Main compared theorem (Theorem B) -/

/-- §§3–4, Theorem B (`thm:B`): let `k = 𝔽_q` of characteristic `p`, `R = k[[t]]`, `K = k((t))`,
`K̄ = AlgebraicClosure K`, `Φ` a `g`-dimensional commutative formal group law over `k`,
`G_Kbar` a semiabelian variety over `K̄` with a `ConstantFormalChart C` over `R` (with explicit
interface fields `C.emb`, `C.emb_injective`, `C.closed_cut_out`), `M ⊆ 𝒫(R)` a finitely generated
`F`-stable `ℤ_p`-submodule of `𝒫(R_∞)`, and `V = ⋃_{n ≥ 0} F^{-n} M`. For every Zariski-closed
subvariety `X ⊆ G_Kbar(K̄)`, `X(K̄) ∩ V` is a finite union of translates `a + T_a` with
`a ∈ V`, `T_a ⊆ V`, and `F(T_a) = T_a`. -/
theorem theorem_B_honest {G_Kbar : SemiabelianVariety (LocalKbar k)}
    (C : ConstantFormalChart p k Φ G_Kbar)
    (M : Submodule ℤ_[p] (FormalPointsInf Φ))
    (hMR : M ≤ FormalPointsInf.PR Φ) (hMfg : M.FG)
    (hFM : ∀ x ∈ M, FormalPointsInf.frobInf x ∈ M)
    (X : Set (SemiabelianVariety.RationalPoints G_Kbar)) (hX : IsClosed X) :
    ∃ A : Set (FormalPointsInf Φ), A.Finite ∧ A ⊆ {x | ∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ M} ∧
      ∃ T : FormalPointsInf Φ → Set (FormalPointsInf Φ),
        (∀ a ∈ A, T a ⊆ {x | ∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ M} ∧
          FormalPointsInf.frobInf '' T a = T a) ∧
        {x | (∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ M) ∧ C.emb x ∈ X} =
          ⋃ a ∈ A, (a + ·) '' T a := by
  sorry

end EvalAndChart

end FormalGroupSection

end OrdinaryML.Honest
