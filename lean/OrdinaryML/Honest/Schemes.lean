-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- `AbelianVariety`, `GroupScheme`, `splitTorus`, `IsTorus`, `IsSemiabelian` adapted from
-- `lsernau/abc-lean` (Apache 2.0); `AbelianVariety.pRank` adapted from
-- `google-deepmind/formal-papers` (Apache 2.0).
module

public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Honest Scheme-Theoretic Semiabelian Varieties over Mathlib

This module defines the real scheme-theoretic objects of the paper directly on top of
Mathlib's `Scheme`, `Grp (Over (Spec (.of R)))`, `IsProper`, `GeometricallyIntegral`,
and `AlgebraicGeometry.pointEquivClosedPoint`:

* `GroupScheme R`: `Grp (Over (Spec (.of R)))` (from `abc_lean`, Apache 2.0).
* `AbelianVariety F`: proper geometrically integral group scheme over `F` (from `abc_lean`),
  with commutativity proved via `AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`.
* `GroupScheme.splitTorus R r`, `GroupScheme.IsTorus`, `GroupScheme.IsSemiabelian` (from `abc_lean`).
* `SemiabelianVariety F`: a bundled commutative, locally-of-finite-type, quasi-compact,
  separated semiabelian group scheme over `F`.
* `RationalPoints G`: the concrete `AddCommGroup` of `F`-points `Spec F ⟶ G` over `Spec F`,
  equipped with the honest Zariski subspace topology induced by mapping each `F`-point to its
  closed point in `G.toGroupScheme.X.left`.
* Proved directly from Mathlib `v4.35.0`:
  - `pointToScheme_injective` (via `AlgebraicGeometry.pointEquivClosedPoint`),
  - `NoetherianSpace (RationalPoints G)`, `T1Space (RationalPoints G)`,
  - `continuous_mapPoints`, `continuous_add_left`, `continuous_neg`,
  - `isClosedEmbedding_of_isClosedImmersion`,
  - `AbelianVariety.nonempty_scheme` (so `topologicalKrullDim ≠ ⊥`),
  - `AbelianVariety.pRank` (over `[IsAlgClosed F]`, as `Module.finrank (ZMod p) A(F)[p]`, adapted from `formal_papers`),
  - `SemiabelianVariety.IsOrdinary`, `IsConstant`, `ConstClosed`, `IsIsogeny`, `InClass`, `IsSpecial`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
open Topology

namespace OrdinaryML.Honest

/-! ## Group schemes, tori, abelian varieties, and semiabelian varieties -/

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

namespace AbelianVariety

variable {F : Type} [Field F]

/-- Every abelian variety is commutative (Mathlib `isCommMonObj_of_isProper_of_geometricallyIntegral`). -/
instance (A : AbelianVariety F) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver

/-- The additive commutative group `A(F)` of `F`-rational points of an abelian variety `A`. -/
def RationalPoints (A : AbelianVariety F) : Type :=
  Additive (𝟙_ (Over (Spec (.of F))) ⟶ A.toOver)

noncomputable instance (A : AbelianVariety F) : AddCommGroup (A.RationalPoints) :=
  inferInstanceAs (AddCommGroup (Additive (𝟙_ (Over (Spec (.of F))) ⟶ A.toOver)))

/-- The `p`-torsion subgroup `A(F)[p]` as a `ZMod p`-vector space. -/
def pTorsion (p : ℕ) (A : AbelianVariety F) : AddSubgroup A.RationalPoints where
  carrier := {x | p • x = 0}
  zero_mem' := smul_zero p
  add_mem' {x y} hx hy := by show p • (x + y) = 0; rw [smul_add, hx, hy, add_zero]
  neg_mem' {x} hx := by show p • (-x) = 0; rw [smul_neg, hx, neg_zero]

noncomputable instance instModuleZModPTorsion (p : ℕ) (A : AbelianVariety F) :
    Module (ZMod p) ↥(A.pTorsion p) :=
  AddCommGroup.zmodModule fun x => Subtype.ext (by
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
    exact x.property)

/-- The underlying scheme of an abelian variety over `F` is nonempty (via the identity section). -/
lemma nonempty_scheme (A : AbelianVariety F) : Nonempty A.toOver.left :=
  ⟨(MonObj.one (X := A.toOver)).left (IsLocalRing.closedPoint F)⟩

/-- The Krull dimension of an abelian variety's underlying scheme is never `⊥`. -/
lemma topologicalKrullDim_ne_bot (A : AbelianVariety F) :
    topologicalKrullDim A.toOver.left ≠ ⊥ := by
  have : Nonempty A.toOver.left := A.nonempty_scheme
  have h0 : Nonempty (TopologicalSpace.IrreducibleCloseds A.toOver.left) :=
    ⟨⟨closure {Classical.arbitrary A.toOver.left}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe (0 : ℕ∞)) Order.krullDim_nonneg)

/-- The `p`-rank of an abelian variety `A` over an algebraically closed field `F`:
`dim_{𝔽_p} A(F)[p]` (adapted from `formal_papers` `AbelianVariety.pRank`, Apache 2.0).
Requires `[IsAlgClosed F]` so that `A(F)[p]` is the geometric `p`-torsion. -/
noncomputable def pRank (p : ℕ) [Fact p.Prime] [IsAlgClosed F] (A : AbelianVariety F) : ℕ :=
  Module.finrank (ZMod p) ↥(A.pTorsion p)

/-- The dimension of an abelian variety `A` as the Krull dimension of its underlying scheme.
Since `A.topologicalKrullDim_ne_bot`, this is exact whenever `topologicalKrullDim A.toOver.left < ⊤`. -/
noncomputable def dim (A : AbelianVariety F) : ℕ :=
  ((topologicalKrullDim A.toOver.left).unbotD 0).toNat

/-- An abelian variety over an algebraically closed field of char `p` is ordinary iff
its geometric `p`-rank equals its dimension. -/
def IsOrdinary (p : ℕ) [Fact p.Prime] [IsAlgClosed F] (A : AbelianVariety F) : Prop :=
  A.pRank p = A.dim

end AbelianVariety

namespace GroupScheme

/-- A group scheme `G` over `k` is semiabelian: it maps surjectively onto an abelian variety `B`
with scheme-theoretic kernel a torus `T` (adapted from `abc_lean`, Apache 2.0). -/
def IsSemiabelian {k : Type} [Field k] (G : GroupScheme k) : Prop :=
  ∃ (T : GroupScheme k) (B : AbelianVariety k) (i : T ⟶ G) (π : G ⟶ .mk B.toOver),
    IsTorus T ∧ Surjective π.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) π.hom.hom η

end GroupScheme

/-! ## Bundled semiabelian varieties and their `L`-rational points -/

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

/-- Morphisms of semiabelian varieties over `F`: homomorphisms of group schemes over `Spec F`. -/
abbrev Hom (G H : SemiabelianVariety F) : Type :=
  G.toGroupScheme ⟶ H.toGroupScheme

/-- The additive commutative group `G(F)` of `F`-rational points of `G`, i.e., sections
`Spec F ⟶ G` over `Spec F`. -/
def RationalPoints (G : SemiabelianVariety F) : Type :=
  Additive (𝟙_ (Over (Spec (.of F))) ⟶ G.toGroupScheme.X)

noncomputable instance (G : SemiabelianVariety F) : AddCommGroup (RationalPoints G) :=
  inferInstanceAs (AddCommGroup (Additive (𝟙_ (Over (Spec (.of F))) ⟶ G.toGroupScheme.X)))

/-- Induced group homomorphism `G(F) →+ H(F)` on `F`-rational points. -/
noncomputable def mapPoints {G H : SemiabelianVariety F} (f : Hom G H) :
    RationalPoints G →+ RationalPoints H where
  toFun P := Additive.ofMul (Additive.toMul P ≫ f.hom.hom)
  map_zero' := by
    change Additive.ofMul ((1 : 𝟙_ (Over (Spec (.of F))) ⟶ G.toGroupScheme.X) ≫ f.hom.hom) =
      Additive.ofMul 1
    congr 1
    exact MonObj.one_comp f.hom.hom
  map_add' P Q := by
    change Additive.ofMul ((Additive.toMul P * Additive.toMul Q) ≫ f.hom.hom) =
      Additive.ofMul ((Additive.toMul P ≫ f.hom.hom) * (Additive.toMul Q ≫ f.hom.hom))
    congr 1
    exact MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) f.hom.hom

@[simp] lemma mapPoints_id (G : SemiabelianVariety F) :
    mapPoints (𝟙 G.toGroupScheme) = AddMonoidHom.id (RationalPoints G) := by
  ext P
  change Additive.ofMul (Additive.toMul P ≫ 𝟙 G.toGroupScheme.X) = P
  rw [Category.comp_id]
  rfl

@[simp] lemma mapPoints_comp {G H K : SemiabelianVariety F} (f : Hom G H) (g : Hom H K) :
    mapPoints (f ≫ g) = (mapPoints g).comp (mapPoints f) := by
  ext P
  change Additive.ofMul (Additive.toMul P ≫ (f.hom.hom ≫ g.hom.hom)) =
    Additive.ofMul ((Additive.toMul P ≫ f.hom.hom) ≫ g.hom.hom)
  rw [Category.assoc]

/-- Canonical map sending an `F`-point `P : Spec F ⟶ G` to the image of the unique point
of `Spec F` inside the underlying topological space of the scheme `G`. -/
noncomputable def pointToScheme {G : SemiabelianVariety F} (P : RationalPoints G) :
    G.toGroupScheme.X.left :=
  (Additive.toMul P).left (IsLocalRing.closedPoint F)

/-- Honest Zariski subspace topology on `G(F)`, induced by `pointToScheme : G(F) → G`. -/
noncomputable instance instTopologicalSpace (G : SemiabelianVariety F) :
    TopologicalSpace (RationalPoints G) :=
  TopologicalSpace.induced (pointToScheme (G := G)) inferInstance

lemma isInducing_pointToScheme (G : SemiabelianVariety F) :
    Topology.IsInducing (pointToScheme (G := G)) :=
  ⟨rfl⟩

lemma pointToScheme_mapPoints {G H : SemiabelianVariety F} (f : Hom G H)
    (P : RationalPoints G) :
    pointToScheme (mapPoints f P) = f.hom.hom.left (pointToScheme P) := by
  change (Additive.toMul P ≫ f.hom.hom).left (IsLocalRing.closedPoint F) =
    f.hom.hom.left ((Additive.toMul P).left (IsLocalRing.closedPoint F))
  rfl

/-- Every homomorphism of semiabelian varieties induces a continuous map on `F`-points. -/
theorem continuous_mapPoints {G H : SemiabelianVariety F} (f : Hom G H) :
    Continuous (mapPoints f) := by
  rw [(isInducing_pointToScheme H).continuous_iff]
  have hfun : (pointToScheme (G := H) ∘ mapPoints f) =
      f.hom.hom.left ∘ pointToScheme (G := G) := funext (pointToScheme_mapPoints f)
  rw [hfun]
  exact f.hom.hom.left.continuous.comp (isInducing_pointToScheme G).continuous

/-- The underlying scheme of a semiabelian variety over `F` is Noetherian. -/
instance isNoetherian_scheme (G : SemiabelianVariety F) :
    AlgebraicGeometry.IsNoetherian G.toGroupScheme.X.left :=
  letI : IsLocallyNoetherian G.toGroupScheme.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian G.toGroupScheme.X.hom
  letI : CompactSpace G.toGroupScheme.X.left :=
    (quasiCompact_iff_compactSpace (f := G.toGroupScheme.X.hom)).mp G.quasiCompact
  AlgebraicGeometry.IsNoetherian.mk

/-- `G(F)` with its Zariski subspace topology is a Noetherian topological space (zero assumptions). -/
instance noetherianSpace_rationalPoints (G : SemiabelianVariety F) :
    TopologicalSpace.NoetherianSpace (RationalPoints G) :=
  (isInducing_pointToScheme G).noetherianSpace

/-- Negation on `G(F)` is continuous (from continuity of the inversion scheme morphism `ι[G]`). -/
theorem continuous_neg (G : SemiabelianVariety F) :
    Continuous (fun x : RationalPoints G => -x) := by
  rw [(isInducing_pointToScheme G).continuous_iff]
  change Continuous (fun x : RationalPoints G =>
    (Additive.toMul x ≫ GrpObj.inv (X := G.toGroupScheme.X)).left (IsLocalRing.closedPoint F))
  exact (GrpObj.inv (X := G.toGroupScheme.X)).left.continuous.comp
    (isInducing_pointToScheme G).continuous

/-- Left translation `a + ·` on `G(F)` is continuous (from continuity of the multiplication
scheme morphism `μ[G]`). -/
theorem continuous_add_left (G : SemiabelianVariety F) (a : RationalPoints G) :
    Continuous (fun x : RationalPoints G => a + x) := by
  let aM : 𝟙_ (Over (Spec (.of F))) ⟶ G.toGroupScheme.X := Additive.toMul a
  let transl : G.toGroupScheme.X ⟶ G.toGroupScheme.X :=
    lift (toUnit G.toGroupScheme.X ≫ aM) (𝟙 G.toGroupScheme.X) ≫ MonObj.mul
  have hcomp : ∀ x : RationalPoints G,
      Additive.toMul (a + x) = Additive.toMul x ≫ transl := fun x => by
    change lift aM (Additive.toMul x) ≫ MonObj.mul =
      Additive.toMul x ≫ lift (toUnit G.toGroupScheme.X ≫ aM) (𝟙 G.toGroupScheme.X) ≫ MonObj.mul
    rw [← Category.assoc]
    congr 1
    ext1
    · simp only [lift_fst, Category.assoc, ← Category.assoc (Additive.toMul x),
        toUnit_unique (Additive.toMul x ≫ toUnit G.toGroupScheme.X) (𝟙 _), Category.id_comp]
    · simp
  rw [(isInducing_pointToScheme G).continuous_iff]
  have hfun : (pointToScheme (G := G) ∘ fun x => a + x) =
      transl.left ∘ pointToScheme (G := G) := by
    ext x
    change (Additive.toMul (a + x)).left (IsLocalRing.closedPoint F) =
      transl.left ((Additive.toMul x).left (IsLocalRing.closedPoint F))
    rw [hcomp x]
    rfl
  rw [hfun]
  exact transl.left.continuous.comp (isInducing_pointToScheme G).continuous

section AlgClosed

variable {L : Type} [Field L] [IsAlgClosed L]

/-- Over an algebraically closed field `L`, `pointToScheme : G(L) → G` is injective
(via Mathlib `AlgebraicGeometry.pointEquivClosedPoint`). -/
theorem pointToScheme_injective (G : SemiabelianVariety L) :
    Function.Injective (pointToScheme (G := G)) := by
  intro P Q hPQ
  let e := pointEquivClosedPoint G.toGroupScheme.X.hom
  have h1 : (Additive.toMul P).left ≫ G.toGroupScheme.X.hom = 𝟙 _ := (Additive.toMul P).w
  have h2 : (Additive.toMul Q).left ≫ G.toGroupScheme.X.hom = 𝟙 _ := (Additive.toMul Q).w
  have heq : e ⟨(Additive.toMul P).left, h1⟩ = e ⟨(Additive.toMul Q).left, h2⟩ :=
    Subtype.ext hPQ
  have hleft : (Additive.toMul P).left = (Additive.toMul Q).left :=
    congrArg Subtype.val (e.injective heq)
  exact Additive.toMul.injective (Over.OverMorphism.ext hleft)

/-- Over an algebraically closed field `L`, `G(L)` is a `T₁` space (every `L`-point maps to
a closed point of `G`). -/
instance t1Space_rationalPoints (G : SemiabelianVariety L) : T1Space (RationalPoints G) where
  t1 P := by
    have hclosed : IsClosed ({pointToScheme P} : Set G.toGroupScheme.X.left) :=
      (pointEquivClosedPoint G.toGroupScheme.X.hom
        ⟨(Additive.toMul P).left, (Additive.toMul P).w⟩).2
    have hpre : ({P} : Set (RationalPoints G)) = pointToScheme ⁻¹' {pointToScheme P} := by
      ext Q
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact (pointToScheme_injective G).eq_iff.symm
    rw [hpre]
    exact hclosed.preimage (isInducing_pointToScheme G).continuous

/-- A closed immersion `j : H ⟶ G` induces an injective closed embedding on `L`-points. -/
theorem injective_of_isClosedImmersion {H G : SemiabelianVariety L} (j : Hom H G)
    (hj : IsClosedImmersion j.hom.hom.left) : Function.Injective (mapPoints j) := by
  intro P Q hPQ
  apply pointToScheme_injective H
  have h := congrArg (pointToScheme (G := G)) hPQ
  simp only [pointToScheme_mapPoints] at h
  exact hj.isClosedEmbedding.injective h

theorem isClosedEmbedding_of_isClosedImmersion {H G : SemiabelianVariety L} (j : Hom H G)
    (hj : IsClosedImmersion j.hom.hom.left) : Topology.IsClosedEmbedding (mapPoints j) := by
  have hind : Topology.IsInducing (mapPoints j) := by
    rw [Topology.isInducing_iff]
    change instTopologicalSpace H = TopologicalSpace.induced (mapPoints j)
      (TopologicalSpace.induced (pointToScheme (G := G)) inferInstance)
    rw [induced_compose]
    have hfun : (pointToScheme (G := G) ∘ mapPoints j) =
        j.hom.hom.left ∘ pointToScheme (G := H) := funext (pointToScheme_mapPoints j)
    rw [hfun, ← induced_compose, ← hj.isClosedEmbedding.isInducing.eq_induced]
    rfl
  refine ⟨⟨hind, injective_of_isClosedImmersion j hj⟩, ?_⟩
  have hrange : Set.range (mapPoints j) =
      pointToScheme (G := G) ⁻¹' Set.range j.hom.hom.left := by
    ext Q
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨pointToScheme P, (pointToScheme_mapPoints j P).symm⟩
    · rintro ⟨x, hx⟩
      have hxclosed : IsClosed ({x} : Set H.toGroupScheme.X.left) := by
        have hQclosed : IsClosed ({pointToScheme Q} : Set G.toGroupScheme.X.left) :=
          (pointEquivClosedPoint G.toGroupScheme.X.hom
            ⟨(Additive.toMul Q).left, (Additive.toMul Q).w⟩).2
        have : ({x} : Set H.toGroupScheme.X.left) = j.hom.hom.left ⁻¹' {pointToScheme Q} := by
          ext y
          simp only [Set.mem_singleton_iff, Set.mem_preimage]
          rw [← hx]
          exact hj.isClosedEmbedding.injective.eq_iff.symm
        rw [this]
        exact hQclosed.preimage j.hom.hom.left.continuous
      let pH := (pointEquivClosedPoint H.toGroupScheme.X.hom).symm ⟨x, hxclosed⟩
      let P : RationalPoints H := Additive.ofMul (Over.homMk pH.1 pH.2)
      refine ⟨P, pointToScheme_injective G ?_⟩
      rw [pointToScheme_mapPoints]
      change j.hom.hom.left (pH.1 (IsLocalRing.closedPoint L)) = pointToScheme Q
      have hpH : pH.1 (IsLocalRing.closedPoint L) = x :=
        congrArg Subtype.val ((pointEquivClosedPoint H.toGroupScheme.X.hom).apply_symm_apply
          ⟨x, hxclosed⟩)
      rw [hpH, hx]
  rw [hrange]
  exact hj.isClosedEmbedding.isClosed_range.preimage (isInducing_pointToScheme G).continuous

end AlgClosed

/-! ## Ordinary, constant, isogeny, class of Theorem A, and special subvarieties -/

section Structure

variable {L : Type} [Field L]

/-- A semiabelian variety `G/L` over an algebraically closed field `L` is ordinary if its
abelian quotient is ordinary (`pRank B = dim B`). -/
def IsOrdinary (p : ℕ) [Fact p.Prime] [IsAlgClosed L] (G : SemiabelianVariety L) : Prop :=
  ∃ (T : GroupScheme L) (B : AbelianVariety L) (i : T ⟶ G.toGroupScheme)
    (π : G.toGroupScheme ⟶ .mk B.toOver),
    GroupScheme.IsTorus T ∧ Surjective π.hom.hom.left ∧
    IsPullback i.hom.hom (toUnit _) π.hom.hom η ∧ B.IsOrdinary p

/-- A semiabelian variety `G/L` is constant (defined over `𝔽̄_p`) if it is isomorphic over `L`
to the base change of a semiabelian variety defined over `AlgebraicClosure (ZMod p)`. -/
def IsConstant (p : ℕ) [Fact p.Prime] (G : SemiabelianVariety L) : Prop :=
  ∃ (G₀ : SemiabelianVariety (AlgebraicClosure (ZMod p)))
    (e : AlgebraicClosure (ZMod p) →+* L),
    Nonempty (GroupScheme.baseChange e G₀.toGroupScheme ≅ G.toGroupScheme)

/-- A closed subset `X ⊆ G(L)` is a constant subvariety if it is the `L`-points of the base change
of a closed subset of a constant model `G₀` over `𝔽̄_p`. -/
def ConstClosed (p : ℕ) [Fact p.Prime] (G : SemiabelianVariety L) : Set (Set (RationalPoints G)) :=
  { X | IsClosed X ∧
    ∃ (G₀ : SemiabelianVariety (AlgebraicClosure (ZMod p)))
      (e : AlgebraicClosure (ZMod p) →+* L)
      (iso : GroupScheme.baseChange e G₀.toGroupScheme ≅ G.toGroupScheme)
      (X₀ : Set G₀.toGroupScheme.X.left),
      IsClosed X₀ ∧
      X = { P : RationalPoints G |
        (pullback.fst G₀.toGroupScheme.X.hom (Spec.map (CommRingCat.ofHom e)))
          (iso.inv.hom.hom.left (pointToScheme P)) ∈ X₀ } }

/-- An isogeny of semiabelian varieties over an algebraically closed field `L`: a homomorphism
surjective on `L`-points with finite kernel on `L`-points. -/
def IsIsogeny [IsAlgClosed L] {G H : SemiabelianVariety L} (f : Hom G H) : Prop :=
  Function.Surjective (mapPoints f) ∧ (mapPoints f).ker.carrier.Finite

/-- A semiabelian variety `G/L` over an algebraically closed field `L` belongs to the class of
Theorem A if there exist an ordinary semiabelian variety `A/L`, a constant semiabelian variety
`C/L`, a group-scheme product `P` of `A` and `C` (with projections `pA, pC` and inclusions
`iA, iC`), and an isogeny `f : P ⟶ G`. -/
def InClass (p : ℕ) [Fact p.Prime] [IsAlgClosed L] (G : SemiabelianVariety L) : Prop :=
  ∃ (A C P : SemiabelianVariety L) (pA : Hom P A) (pC : Hom P C)
    (iA : Hom A P) (iC : Hom C P) (f : Hom P G),
    IsOrdinary p A ∧ IsConstant p C ∧
    (∀ x, mapPoints pA (mapPoints iA x) = x) ∧
    (∀ x, mapPoints pC (mapPoints iA x) = 0) ∧
    (∀ y, mapPoints pA (mapPoints iC y) = 0) ∧
    (∀ y, mapPoints pC (mapPoints iC y) = y) ∧
    (∀ z, mapPoints iA (mapPoints pA z) + mapPoints iC (mapPoints pC z) = z) ∧
    IsIsogeny f

/-- Special subvariety (`eq:special`): `X = a + j(π⁻¹(X₀))` for a semiabelian subvariety
`j : H ↪ G` (closed immersion), a surjective homomorphism `π : H ⟶ H₀` onto a constant
semiabelian variety `H₀`, a constant subvariety `X₀ ⊆ H₀`, and a point `a ∈ G(L)`. -/
def IsSpecial (p : ℕ) [Fact p.Prime] {G : SemiabelianVariety L}
    (X : Set (RationalPoints G)) : Prop :=
  ∃ (a : RationalPoints G) (H H₀ : SemiabelianVariety L) (j : Hom H G) (π : Hom H H₀)
    (X₀ : Set (RationalPoints H₀)),
    IsClosedImmersion j.hom.hom.left ∧ Function.Surjective (mapPoints π) ∧
    IsConstant p H₀ ∧ X₀ ∈ ConstClosed p H₀ ∧
    X = (a + ·) '' (mapPoints j '' (mapPoints π ⁻¹' X₀))

end Structure

end SemiabelianVariety

end OrdinaryML.Honest
