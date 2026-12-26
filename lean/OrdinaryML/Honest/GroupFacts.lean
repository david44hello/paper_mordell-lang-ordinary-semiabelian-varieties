-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.Schemes
public import OrdinaryML.Honest.LocalDefs
public import OrdinaryML.World

/-! # Group operations, dimensions and background geometry for the global argument -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
open Topology Polynomial

namespace OrdinaryML.Honest

section SchemeGroupHoms

variable {L : Type} [Field L]

/-- Zero homomorphism `0 : G ⟶ H` of semiabelian varieties over `L`. -/
noncomputable def SemiabelianVariety.zeroHom (G H : SemiabelianVariety L) :
    SemiabelianVariety.Hom G H :=
  let f : G.toGroupScheme.X ⟶ H.toGroupScheme.X := toUnit G.toGroupScheme.X ≫ η[H.toGroupScheme.X]
  haveI : IsMonHom f :=
    { one_hom := by
        change η[G.toGroupScheme.X] ≫ toUnit G.toGroupScheme.X ≫ η[H.toGroupScheme.X] =
          η[H.toGroupScheme.X]
        rw [← Category.assoc, toUnit_unique (η ≫ toUnit G.toGroupScheme.X) (𝟙 _), Category.id_comp]
      mul_hom := by
        have hf : f = (1 : G.toGroupScheme.X ⟶ H.toGroupScheme.X) := rfl
        have hlhs : μ[G.toGroupScheme.X] ≫ f = 1 := by
          rw [hf]; exact MonObj.comp_one _
        have hrhs : (f ⊗ₘ f) ≫ μ[H.toGroupScheme.X] =
            (CartesianMonoidalCategory.fst G.toGroupScheme.X G.toGroupScheme.X ≫ f) *
            (CartesianMonoidalCategory.snd G.toGroupScheme.X G.toGroupScheme.X ≫ f) := by
          change (f ⊗ₘ f) ≫ μ[H.toGroupScheme.X] =
            lift (fst G.toGroupScheme.X G.toGroupScheme.X ≫ f)
              (snd G.toGroupScheme.X G.toGroupScheme.X ≫ f) ≫ μ[H.toGroupScheme.X]
          congr 1
        rw [hlhs, hrhs, hf, MonObj.comp_one, MonObj.comp_one, _root_.mul_one] }
  Grp.homMk (A := G.toGroupScheme) (B := H.toGroupScheme) f

lemma SemiabelianVariety.mapPoints_zeroHom (G H : SemiabelianVariety L)
    (x : SemiabelianVariety.RationalPoints G) :
    SemiabelianVariety.mapPoints (SemiabelianVariety.zeroHom G H) x = 0 := by
  change Additive.ofMul (Additive.toMul x ≫ (1 : G.toGroupScheme.X ⟶ H.toGroupScheme.X)) =
    Additive.ofMul 1
  congr 1
  exact MonObj.comp_one _

/-- Pointwise sum `f + g : G ⟶ H` of homomorphisms into a commutative semiabelian variety `H`. -/
noncomputable def SemiabelianVariety.addHom {G H : SemiabelianVariety L}
    (f g : SemiabelianVariety.Hom G H) : SemiabelianVariety.Hom G H :=
  let h : G.toGroupScheme.X ⟶ H.toGroupScheme.X := f.hom.hom * g.hom.hom
  haveI : IsMonHom h :=
    { one_hom := by
        change η[G.toGroupScheme.X] ≫ (f.hom.hom * g.hom.hom) = η[H.toGroupScheme.X]
        rw [MonObj.comp_mul, IsMonHom.one_hom, IsMonHom.one_hom]
        change (1 : 𝟙_ (Over (Spec (.of L))) ⟶ H.toGroupScheme.X) * 1 = 1
        exact _root_.mul_one 1
      mul_hom := by
        have hlift : ∀ (u v : G.toGroupScheme.X ⟶ H.toGroupScheme.X),
            (u ⊗ₘ v) ≫ μ[H.toGroupScheme.X] =
            (CartesianMonoidalCategory.fst G.toGroupScheme.X G.toGroupScheme.X ≫ u) *
            (CartesianMonoidalCategory.snd G.toGroupScheme.X G.toGroupScheme.X ≫ v) := fun u v => by
          change (u ⊗ₘ v) ≫ μ[H.toGroupScheme.X] =
            lift (fst G.toGroupScheme.X G.toGroupScheme.X ≫ u)
              (snd G.toGroupScheme.X G.toGroupScheme.X ≫ v) ≫ μ[H.toGroupScheme.X]
          congr 1
        rw [show μ[G.toGroupScheme.X] ≫ h =
            (μ[G.toGroupScheme.X] ≫ f.hom.hom) * (μ[G.toGroupScheme.X] ≫ g.hom.hom) from
              MonObj.comp_mul _ _ _,
          hlift h h,
          IsMonHom.mul_hom f.hom.hom, IsMonHom.mul_hom g.hom.hom,
          hlift f.hom.hom f.hom.hom, hlift g.hom.hom g.hom.hom,
          show fst G.toGroupScheme.X G.toGroupScheme.X ≫ h =
            (fst _ _ ≫ f.hom.hom) * (fst _ _ ≫ g.hom.hom) from MonObj.comp_mul _ _ _,
          show snd G.toGroupScheme.X G.toGroupScheme.X ≫ h =
            (snd _ _ ≫ f.hom.hom) * (snd _ _ ≫ g.hom.hom) from MonObj.comp_mul _ _ _]
        exact mul_mul_mul_comm _ _ _ _ }
  Grp.homMk (A := G.toGroupScheme) (B := H.toGroupScheme) h

lemma SemiabelianVariety.mapPoints_addHom {G H : SemiabelianVariety L}
    (f g : SemiabelianVariety.Hom G H) :
    SemiabelianVariety.mapPoints (SemiabelianVariety.addHom f g) =
      SemiabelianVariety.mapPoints f + SemiabelianVariety.mapPoints g := by
  ext x
  change Additive.ofMul (Additive.toMul x ≫ (f.hom.hom * g.hom.hom)) =
    Additive.ofMul ((Additive.toMul x ≫ f.hom.hom) * (Additive.toMul x ≫ g.hom.hom))
  congr 1
  exact MonObj.comp_mul _ _ _

/-- Negation homomorphism `[-1] : G ⟶ G` on a commutative semiabelian variety `G`. -/
noncomputable def SemiabelianVariety.negHom (G : SemiabelianVariety L) :
    SemiabelianVariety.Hom G G :=
  let invM : G.toGroupScheme.X ⟶ G.toGroupScheme.X := GrpObj.inv (X := G.toGroupScheme.X)
  haveI : IsMonHom invM :=
    { one_hom := GrpObj.one_inv
      mul_hom := by
        have hlift : (invM ⊗ₘ invM) ≫ μ[G.toGroupScheme.X] =
            (CartesianMonoidalCategory.fst G.toGroupScheme.X G.toGroupScheme.X ≫ invM) *
            (CartesianMonoidalCategory.snd G.toGroupScheme.X G.toGroupScheme.X ≫ invM) := by
          change (invM ⊗ₘ invM) ≫ μ[G.toGroupScheme.X] =
            lift (fst G.toGroupScheme.X G.toGroupScheme.X ≫ invM)
              (snd G.toGroupScheme.X G.toGroupScheme.X ≫ invM) ≫ μ[G.toGroupScheme.X]
          congr 1
        have hmul : μ[G.toGroupScheme.X] =
            (CartesianMonoidalCategory.fst G.toGroupScheme.X G.toGroupScheme.X) *
            (CartesianMonoidalCategory.snd G.toGroupScheme.X G.toGroupScheme.X) := by
          change μ[G.toGroupScheme.X] =
            lift (fst G.toGroupScheme.X G.toGroupScheme.X)
              (snd G.toGroupScheme.X G.toGroupScheme.X) ≫ μ[G.toGroupScheme.X]
          rw [lift_fst_snd, Category.id_comp]
        rw [hlift, hmul]
        change ((fst G.toGroupScheme.X G.toGroupScheme.X *
            snd G.toGroupScheme.X G.toGroupScheme.X)⁻¹) =
          (fst G.toGroupScheme.X G.toGroupScheme.X)⁻¹ *
            (snd G.toGroupScheme.X G.toGroupScheme.X)⁻¹
        exact mul_inv _ _ }
  Grp.homMk (A := G.toGroupScheme) (B := G.toGroupScheme) invM

lemma SemiabelianVariety.mapPoints_negHom (G : SemiabelianVariety L)
    (x : SemiabelianVariety.RationalPoints G) :
    SemiabelianVariety.mapPoints (SemiabelianVariety.negHom G) x = -x := by
  change Additive.ofMul (Additive.toMul x ≫ GrpObj.inv) =
    Additive.ofMul (Additive.toMul x)⁻¹
  rfl

/-- Natural-number multiplication `[n] : G ⟶ G` as a real group-scheme homomorphism. -/
noncomputable def SemiabelianVariety.nsmulHom (G : SemiabelianVariety L) :
    ℕ → SemiabelianVariety.Hom G G
  | 0 => SemiabelianVariety.zeroHom G G
  | n + 1 => SemiabelianVariety.addHom (nsmulHom G n) (𝟙 G.toGroupScheme)

lemma SemiabelianVariety.mapPoints_nsmulHom (G : SemiabelianVariety L) (n : ℕ)
    (x : SemiabelianVariety.RationalPoints G) :
    SemiabelianVariety.mapPoints (SemiabelianVariety.nsmulHom G n) x = n • x := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    exact SemiabelianVariety.mapPoints_zeroHom G G x
  | succ n ih =>
    change SemiabelianVariety.mapPoints
      (SemiabelianVariety.addHom (SemiabelianVariety.nsmulHom G n) (𝟙 G.toGroupScheme)) x =
      (n + 1) • x
    rw [SemiabelianVariety.mapPoints_addHom, AddMonoidHom.add_apply, ih,
      SemiabelianVariety.mapPoints_id, AddMonoidHom.id_apply, succ_nsmul]

/-- Integer multiplication `[n] : G ⟶ G` as a real group-scheme homomorphism. -/
noncomputable def SemiabelianVariety.zsmulHom (G : SemiabelianVariety L) :
    ℤ → SemiabelianVariety.Hom G G
  | Int.ofNat n => SemiabelianVariety.nsmulHom G n
  | Int.negSucc n => (SemiabelianVariety.nsmulHom G (n + 1)) ≫ SemiabelianVariety.negHom G

lemma SemiabelianVariety.mapPoints_zsmulHom (G : SemiabelianVariety L) (n : ℤ)
    (x : SemiabelianVariety.RationalPoints G) :
    SemiabelianVariety.mapPoints (SemiabelianVariety.zsmulHom G n) x = n • x := by
  cases n with
  | ofNat n =>
    simpa [SemiabelianVariety.zsmulHom] using SemiabelianVariety.mapPoints_nsmulHom G n x
  | negSucc n =>
    change SemiabelianVariety.mapPoints
      (SemiabelianVariety.nsmulHom G (n + 1) ≫ SemiabelianVariety.negHom G) x =
      Int.negSucc n • x
    rw [SemiabelianVariety.mapPoints_comp, AddMonoidHom.comp_apply,
      SemiabelianVariety.mapPoints_nsmulHom, SemiabelianVariety.mapPoints_negHom, negSucc_zsmul]

lemma SemiabelianVariety.isClosed_of_constClosed (p : ℕ) [Fact p.Prime]
    (G : SemiabelianVariety L) (X : Set (SemiabelianVariety.RationalPoints G))
    (hX : X ∈ SemiabelianVariety.ConstClosed p G) : IsClosed X :=
  hX.1

lemma SemiabelianVariety.univ_constClosed (p : ℕ) [Fact p.Prime]
    (G : SemiabelianVariety L) (hG : SemiabelianVariety.IsConstant p G) :
    (Set.univ : Set (SemiabelianVariety.RationalPoints G)) ∈ SemiabelianVariety.ConstClosed p G := by
  obtain ⟨G₀, e, ⟨iso⟩⟩ := hG
  exact ⟨isClosed_univ, G₀, e, iso, Set.univ, isClosed_univ, rfl⟩

/-- Abelian quotient dimension of a semiabelian variety `G/L` (extracted from `G.isSemiabelian`;
independent of the presentation by the assumed `GroupFacts.abQuot_invariants_unique`). -/
noncomputable def SemiabelianVariety.abDim (G : SemiabelianVariety L) : ℕ :=
  (G.isSemiabelian.choose_spec.choose).dim

/-- Geometric `p`-rank of the abelian quotient of a semiabelian variety `G/L` over an algebraically
closed field `L` (independent of the presentation by the assumed `abQuot_invariants_unique`). -/
noncomputable def SemiabelianVariety.pRank (p : ℕ) [Fact p.Prime] [IsAlgClosed L]
    (G : SemiabelianVariety L) : ℕ :=
  (G.isSemiabelian.choose_spec.choose).pRank p

/-- Honest scheme-level predicate: `G` is isomorphic to an abelian variety over `L`. -/
def SemiabelianVariety.IsAbelian (G : SemiabelianVariety L) : Prop :=
  ∃ B : AbelianVariety L, Nonempty (G.toGroupScheme ≅ .mk B.toOver)

end SchemeGroupHoms

/-! ## Clean separation of standard SGA3/Milne foundations vs published `[PR]`/`[Z]`/`[GM]` inputs -/

section TheoremAHonest

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]

open SemiabelianVariety in
/-- Closed connected subgroups of tori and abelian varieties and quotients of tori.
These are the usual closure properties from the character lattice description
of tori and properness of abelian varieties. -/
structure SubgroupInputs (L : Type) [Field L] [IsAlgClosed L] : Prop where
  subtorus : ∀ {U T : SemiabelianVariety L} (i : Hom U T),
    IsClosedImmersion i.hom.hom.left → GroupScheme.IsTorus T.toGroupScheme →
      GroupScheme.IsTorus U.toGroupScheme
  quotientTorus : ∀ {T Q : SemiabelianVariety L} (f : Hom T Q),
    Function.Surjective (mapPoints f) → GroupScheme.IsTorus T.toGroupScheme →
      GroupScheme.IsTorus Q.toGroupScheme
  subabelian : ∀ {U A : SemiabelianVariety L} (i : Hom U A),
    IsClosedImmersion i.hom.hom.left → A.IsAbelian → U.IsAbelian

open SemiabelianVariety in
/-- Choose bases of the character lattices. Here rank is the rank of Hom(G, 𝔾ₘ).
Only for tori do we assume full faithfulness and exactness for embeddings. -/
structure CharacterLattices (L : Type) [Field L] where
  rank : SemiabelianVariety L → ℕ
  pull : ∀ {A B : SemiabelianVariety L}, Hom A B → (Fin (rank B) → ℤ) →ₗ[ℤ] (Fin (rank A) → ℤ)
  id : ∀ A : SemiabelianVariety L, pull (𝟙 A.toGroupScheme : Hom A A) = LinearMap.id
  comp : ∀ {A B C : SemiabelianVariety L} (f : Hom A B) (g : Hom B C),
    pull (f ≫ g : Hom A C) = (pull f).comp (pull g)
  duality : ∀ {A B : SemiabelianVariety L},
    GroupScheme.IsTorus A.toGroupScheme → GroupScheme.IsTorus B.toGroupScheme →
    Function.Bijective (pull (A := A) (B := B))
  restriction : ∀ {A B : SemiabelianVariety L} (i : Hom A B),
    GroupScheme.IsTorus B.toGroupScheme → IsClosedImmersion i.hom.hom.left →
    Function.Surjective (pull i)

/-- Background facts on semiabelian varieties over an algebraically closed field.
The pointwise Frobenius factorization, complementary ranks, Frobenius difference
isogeny and splitting of subgroups of products are deduced separately. -/
structure GroupFacts where
  /-- Semiabelian varieties over `L` are irreducible. -/
  irreducibleSpace : ∀ G : SemiabelianVariety L, IrreducibleSpace (SemiabelianVariety.RationalPoints G)
  /-- Finiteness of geometric `p`-torsion and finite Krull dimension of abelian varieties
  (certifying that `AbelianVariety.pRank` and `AbelianVariety.dim` never hit silent-zero defaults). -/
  finite_pTorsion : ∀ A : AbelianVariety L, (A.pTorsion p : Set A.RationalPoints).Finite
  krullDim_scheme_lt_top : ∀ A : AbelianVariety L, topologicalKrullDim A.toOver.left < ⊤
  /-- Barsotti–Chevalley uniqueness of abelian quotient invariants: any two semiabelian extensions
  `0 → T → G → B → 0` have the same abelian quotient dimension and geometric `p`-rank. -/
  abQuot_invariants_unique : ∀ (G : SemiabelianVariety L)
    (T : GroupScheme L) (B : AbelianVariety L)
    (i : T ⟶ G.toGroupScheme) (π : G.toGroupScheme ⟶ .mk B.toOver),
    GroupScheme.IsTorus T → Surjective π.hom.hom.left →
    IsPullback i.hom.hom (toUnit _) π.hom.hom η →
    B.dim = G.abDim ∧ B.pRank p = G.pRank p
  /-- Categorical product of two semiabelian varieties over `L` with projections & inclusions. -/
  prod : SemiabelianVariety L → SemiabelianVariety L → SemiabelianVariety L
  fst : ∀ {A B : SemiabelianVariety L}, SemiabelianVariety.Hom (prod A B) A
  snd : ∀ {A B : SemiabelianVariety L}, SemiabelianVariety.Hom (prod A B) B
  inl : ∀ {A B : SemiabelianVariety L}, SemiabelianVariety.Hom A (prod A B)
  inr : ∀ {A B : SemiabelianVariety L}, SemiabelianVariety.Hom B (prod A B)
  hom_fst_inl : ∀ {A B} (x : SemiabelianVariety.RationalPoints A),
    SemiabelianVariety.mapPoints (fst (B := B)) (SemiabelianVariety.mapPoints inl x) = x
  hom_snd_inl : ∀ {A B} (x : SemiabelianVariety.RationalPoints A),
    SemiabelianVariety.mapPoints (snd (B := B)) (SemiabelianVariety.mapPoints inl x) = 0
  hom_fst_inr : ∀ {A B} (y : SemiabelianVariety.RationalPoints B),
    SemiabelianVariety.mapPoints (fst (A := A)) (SemiabelianVariety.mapPoints inr y) = 0
  hom_snd_inr : ∀ {A B} (y : SemiabelianVariety.RationalPoints B),
    SemiabelianVariety.mapPoints (snd (A := A)) (SemiabelianVariety.mapPoints inr y) = y
  hom_inl_add_inr : ∀ {A B} (z : SemiabelianVariety.RationalPoints (prod A B)),
    SemiabelianVariety.mapPoints inl (SemiabelianVariety.mapPoints fst z) +
      SemiabelianVariety.mapPoints inr (SemiabelianVariety.mapPoints snd z) = z
  /-- Scheme-theoretic image of a homomorphism of semiabelian varieties. -/
  exists_image : ∀ {G H : SemiabelianVariety L} (f : SemiabelianVariety.Hom G H),
    ∃ (U : SemiabelianVariety L) (s : SemiabelianVariety.Hom G U) (j : SemiabelianVariety.Hom U H),
      IsClosedImmersion j.hom.hom.left ∧ Function.Surjective (SemiabelianVariety.mapPoints s) ∧
      ∀ x, SemiabelianVariety.mapPoints j (SemiabelianVariety.mapPoints s x) =
        SemiabelianVariety.mapPoints f x
  /-- `p`-rank is bounded by abelian dimension. -/
  pRank_le_abDim : ∀ G : SemiabelianVariety L, G.pRank p ≤ G.abDim
  /-- Semiabelian quotient of an abelian variety is abelian; torus ∩ abelian is finite. -/
  isAbelian_of_surjective : ∀ {A U : SemiabelianVariety L} (s : SemiabelianVariety.Hom A U),
    A.IsAbelian → Function.Surjective (SemiabelianVariety.mapPoints s) → U.IsAbelian
  finite_inter_torus_abelian : ∀ {G T A : SemiabelianVariety L}
    (i : SemiabelianVariety.Hom T G) (j : SemiabelianVariety.Hom A G),
    IsClosedImmersion i.hom.hom.left → IsClosedImmersion j.hom.hom.left →
    GroupScheme.IsTorus T.toGroupScheme → A.IsAbelian →
    (Set.range (SemiabelianVariety.mapPoints i) ∩ Set.range (SemiabelianVariety.mapPoints j)).Finite
  subgroupFacts : SubgroupInputs L
  /-- Character duality for split tori (Milne, Algebraic Groups, §12).
  Over L all tori split. -/
  characters : CharacterLattices L
  /-- The restriction of an ample line bundle along the embedding of an
  abelian subvariety is ample. The corresponding polarization is the
  composite with the dual of the embedding. Here f is this dual after
  the polarization of A. -/
  polarization : ∀ {U A : SemiabelianVariety L} (i : SemiabelianVariety.Hom U A),
    IsClosedImmersion i.hom.hom.left → A.IsAbelian →
    ∃ (V : SemiabelianVariety L) (f : SemiabelianVariety.Hom A V),
      SemiabelianVariety.IsIsogeny (G := U) (H := V) (i ≫ f)
  /-- Products and rigidity for constant groups. -/
  isConstant_prod : ∀ A B : SemiabelianVariety L, A.IsConstant p → B.IsConstant p →
    (prod A B).IsConstant p
  /-- Divisibility on geometric points. -/
  divisible : ∀ (G : SemiabelianVariety L) (x : SemiabelianVariety.RationalPoints G) (n : ℕ),
    n ≠ 0 → ∃ y, n • y = x
  /-- A surjective homomorphism induces the quotient topology. -/
  quotientMap : ∀ {G H : SemiabelianVariety L} (f : SemiabelianVariety.Hom G H),
    Function.Surjective (SemiabelianVariety.mapPoints f) →
    Topology.IsQuotientMap (SemiabelianVariety.mapPoints f)
  isClosedMap_of_finite_ker : ∀ {G H : SemiabelianVariety L} (f : SemiabelianVariety.Hom G H),
    (SemiabelianVariety.mapPoints f).ker.carrier.Finite →
    IsClosedMap (SemiabelianVariety.mapPoints f)
  /-- SGA 3 quotients, identity components, factorization through closed immersions, stabilizer quotients, isogeny reversal. -/
  exists_quotient : ∀ (G : SemiabelianVariety L)
    (B : AddSubgroup (SemiabelianVariety.RationalPoints G)),
    IsClosed (B : Set (SemiabelianVariety.RationalPoints G)) →
    ∃ (Q : SemiabelianVariety L) (ρ : SemiabelianVariety.Hom G Q),
      Function.Surjective (SemiabelianVariety.mapPoints ρ) ∧
      (SemiabelianVariety.mapPoints ρ).ker = B ∧
      ∀ H (f : SemiabelianVariety.Hom G H), B ≤ (SemiabelianVariety.mapPoints f).ker →
        ∃ g : SemiabelianVariety.Hom Q H,
          ∀ x, SemiabelianVariety.mapPoints g (SemiabelianVariety.mapPoints ρ x) =
            SemiabelianVariety.mapPoints f x
  exists_identityComponent : ∀ (G : SemiabelianVariety L)
    (S : AddSubgroup (SemiabelianVariety.RationalPoints G)),
    IsClosed (S : Set (SemiabelianVariety.RationalPoints G)) →
    ∃ (H : SemiabelianVariety L) (j : SemiabelianVariety.Hom H G)
      (c : Finset (SemiabelianVariety.RationalPoints G)),
      IsClosedImmersion j.hom.hom.left ∧ Set.range (SemiabelianVariety.mapPoints j) ⊆ S ∧
      (S : Set (SemiabelianVariety.RationalPoints G)) ⊆
        ⋃ x ∈ c, (x + ·) '' Set.range (SemiabelianVariety.mapPoints j)
  exists_factor : ∀ {H G K : SemiabelianVariety L}
    (j : SemiabelianVariety.Hom H G) (f : SemiabelianVariety.Hom K G),
    IsClosedImmersion j.hom.hom.left →
    Set.range (SemiabelianVariety.mapPoints f) ⊆ Set.range (SemiabelianVariety.mapPoints j) →
    ∃ g : SemiabelianVariety.Hom K H,
      ∀ x, SemiabelianVariety.mapPoints j (SemiabelianVariety.mapPoints g x) =
        SemiabelianVariety.mapPoints f x
  stabQuotObj : ∀ G : SemiabelianVariety L, Set (SemiabelianVariety.RationalPoints G) →
    SemiabelianVariety L
  stabQuot : ∀ (G : SemiabelianVariety L) (X : Set (SemiabelianVariety.RationalPoints G)),
    SemiabelianVariety.Hom G (stabQuotObj G X)
  stabQuot_surjective : ∀ (G : SemiabelianVariety L) (X : Set (SemiabelianVariety.RationalPoints G)),
    IsClosed X → Function.Surjective (SemiabelianVariety.mapPoints (stabQuot G X))
  mem_ker_stabQuot : ∀ (G : SemiabelianVariety L) (X : Set (SemiabelianVariety.RationalPoints G)),
    IsClosed X → ∀ g, SemiabelianVariety.mapPoints (stabQuot G X) g = 0 ↔ (g + ·) '' X = X
  exists_isogeny_reverse : ∀ {G H : SemiabelianVariety L} (f : SemiabelianVariety.Hom G H),
    Function.Surjective (SemiabelianVariety.mapPoints f) →
    (SemiabelianVariety.mapPoints f).ker.carrier.Finite →
    ∃ (f' : SemiabelianVariety.Hom H G) (n : ℕ), 0 < n ∧
      Function.Surjective (SemiabelianVariety.mapPoints f') ∧
      (SemiabelianVariety.mapPoints f').ker.carrier.Finite ∧
      ∀ x, SemiabelianVariety.mapPoints f' (SemiabelianVariety.mapPoints f x) = n • x

end TheoremAHonest

end OrdinaryML.Honest
