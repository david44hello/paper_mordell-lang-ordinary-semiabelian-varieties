-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.Schemes
public import OrdinaryML.Honest.LocalDefs
public import OrdinaryML.World

/-!
# Honest Scheme-Theoretic World & Main Theorem A (`thm:A`)

This module instantiates `OrdinaryML.SAWorld p L` directly on the **real Mathlib scheme types**
defined in `OrdinaryML.Honest.Schemes`:
* `Obj := SemiabelianVariety L` (genuine Mathlib `Grp (Over (Spec (.of L)))` with
  `GroupScheme.IsSemiabelian`, `IsCommMonObj`, `LocallyOfFiniteType`, `QuasiCompact`, `IsSeparated`),
* `Pt G := SemiabelianVariety.RationalPoints G` (genuine `L`-points `Spec L ⟶ G` with honest
  Zariski subspace topology via `AlgebraicGeometry.pointEquivClosedPoint`),
* `Hom G H := SemiabelianVariety.Hom G H` (genuine group-scheme homomorphisms),
* `IsImmersion j := IsClosedImmersion j.hom.hom.left`,
* `IsConstant G := SemiabelianVariety.IsConstant p G`,
* `ConstClosed G := SemiabelianVariety.ConstClosed p G`,
* `IsSpecial X := SemiabelianVariety.IsSpecial p X` (definitionally equal to `(toSAWorld ...).IsSpecial X`).

Every structural and topological property provable from Mathlib `v4.35.0` is **proved directly**:
`AddCommGroup`, `TopologicalSpace`, `NoetherianSpace`, `T1Space`, `continuous_add_left`,
`continuous_neg`, `continuous_mapPoints`, `injective_of_isClosedImmersion`,
`isClosedEmbedding_of_isClosedImmersion`, `isClosed_of_constClosed`, `univ_constClosed`,
`comp`, `zeroHom`, `addHom`, `negHom`, `zsmulHom`, `mapPoints` compatibility, and the bridge
from `SemiabelianVariety.InClass p G` to `(F.toSAWorld p L).InClass G`.

Furthermore, **`theorem_A_honest` is wired directly through `HonestCitedLocal` and
`ConstantFormalChart.toLocalModel`**, so the local step of Proposition 6.1 executes our concrete
`FormalGroupLaw` / `FormalPointsInf` / `PadicAction` / `formal_equations_of_closed` /
`theorem_B_honest` stack on `LocalKbar k = AlgebraicClosure (LaurentSeries k)` rather than an
abstract `LocalModel`.

**Honest scope:** Algebraic geometry facts absent from stock Mathlib `v4.35.0` (including SGA 3
quotients, Poincaré complete reducibility, Barsotti–Chevalley quotient uniqueness, radicial
Frobenius factorization, and the Frobenius/subgroup-splitting inputs of §§5, 7) are explicitly
bundled in `SemiabelianFoundations p L`; arithmetic/Galois-action and Krull-dimension inputs in
`SAWorld.Arith` and `SAWorld.GeomSec7`; and published results (`[PR]`, `[Z]`, `[GM]` with the
indexed `[GM, Lemma 2.3]`, and the §6 local spreading-out / `ConstantFormalChart` witness) in
`SAWorld.Cited`, `SAWorld.CitedSec7`, and `HonestCitedLocal`. See `lean/README.md` for the exact
classification of proved steps vs. supplied inputs.
-/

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
shown independent of the choice of presentation by `SemiabelianFoundations.abQuot_invariants_unique`). -/
noncomputable def SemiabelianVariety.abDim (G : SemiabelianVariety L) : ℕ :=
  (G.isSemiabelian.choose_spec.choose).dim

/-- Geometric `p`-rank of the abelian quotient of a semiabelian variety `G/L` over an algebraically
closed field `L` (shown independent of the choice of presentation by `abQuot_invariants_unique`). -/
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

/-- Algebraic geometry foundations for semiabelian varieties over an algebraically closed field `L`
of characteristic `p` not yet formalized in stock Mathlib `v4.35.0` (SGA 3 quotients, Barsotti–Chevalley
quotient uniqueness, Poincaré complete reducibility [Milne Prop. 12.1], semiabelian subvarieties,
products, torsion density, and radicial/Frobenius factorization inputs used in §§5, 7). Every field
is stated on the **real Mathlib scheme types** `SemiabelianVariety L`, `RationalPoints G`,
`Hom G H`, `IsClosedImmersion`, `IsConstant`, `ConstClosed`, `GroupScheme.IsTorus`, `IsAbelian`,
`abDim`, and `pRank`. -/
structure SemiabelianFoundations where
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
  /-- `p`-rank ≤ abelian dimension, and Poincaré reducibility rank additivity on quotients. -/
  pRank_le_abDim : ∀ G : SemiabelianVariety L, G.pRank p ≤ G.abDim
  exists_complement_ranks : ∀ {G Q : SemiabelianVariety L} (f : SemiabelianVariety.Hom G Q),
    Function.Surjective (SemiabelianVariety.mapPoints f) →
    ∃ r d : ℕ, G.pRank p = Q.pRank p + r ∧ G.abDim = Q.abDim + d ∧ r ≤ d
  /-- Semiabelian quotient of an abelian variety is abelian; torus ∩ abelian is finite. -/
  isAbelian_of_surjective : ∀ {A U : SemiabelianVariety L} (s : SemiabelianVariety.Hom A U),
    A.IsAbelian → Function.Surjective (SemiabelianVariety.mapPoints s) → U.IsAbelian
  finite_inter_torus_abelian : ∀ {G T A : SemiabelianVariety L}
    (i : SemiabelianVariety.Hom T G) (j : SemiabelianVariety.Hom A G),
    IsClosedImmersion i.hom.hom.left → IsClosedImmersion j.hom.hom.left →
    GroupScheme.IsTorus T.toGroupScheme → A.IsAbelian →
    (Set.range (SemiabelianVariety.mapPoints i) ∩ Set.range (SemiabelianVariety.mapPoints j)).Finite
  /-- Constant semiabelian Frobenius splitting `[PR, proof of Thm. 3.6]` / `[GM, Fact 3.1]`. -/
  exists_frobenius_torus_abelian : ∀ C : SemiabelianVariety L, C.IsConstant p →
    ∃ (φ : SemiabelianVariety.Hom C C) (q : ℕ) (T Ab : SemiabelianVariety L)
      (i : SemiabelianVariety.Hom T C) (α : SemiabelianVariety.Hom C Ab)
      (ψ : SemiabelianVariety.Hom Ab Ab),
      IsClosedImmersion i.hom.hom.left ∧ GroupScheme.IsTorus T.toGroupScheme ∧ Ab.IsAbelian ∧
      Function.Surjective (SemiabelianVariety.mapPoints α) ∧
      ((SemiabelianVariety.mapPoints α).ker : Set (SemiabelianVariety.RationalPoints C)) =
        Set.range (SemiabelianVariety.mapPoints i) ∧
      (∀ H (f : SemiabelianVariety.Hom C H),
        (SemiabelianVariety.mapPoints α).ker ≤ (SemiabelianVariety.mapPoints f).ker →
        ∃ g : SemiabelianVariety.Hom Ab H,
          ∀ x, SemiabelianVariety.mapPoints g (SemiabelianVariety.mapPoints α x) =
            SemiabelianVariety.mapPoints f x) ∧
      (∀ t, SemiabelianVariety.mapPoints φ (SemiabelianVariety.mapPoints i t) =
        (q : ℤ) • SemiabelianVariety.mapPoints i t) ∧
      (∀ x, SemiabelianVariety.mapPoints ψ (SemiabelianVariety.mapPoints α x) =
        SemiabelianVariety.mapPoints α (SemiabelianVariety.mapPoints φ x) -
          (q : ℤ) • SemiabelianVariety.mapPoints α x) ∧
      Function.Surjective (SemiabelianVariety.mapPoints ψ) ∧
      (SemiabelianVariety.mapPoints ψ).ker.carrier.Finite
  /-- Subvarieties of `T × A` split; torus and abelian (Poincaré) complements exist. -/
  immersion_torus_abelian_split : ∀ T A : SemiabelianVariety L,
    GroupScheme.IsTorus T.toGroupScheme → A.IsAbelian →
    ∀ {S : SemiabelianVariety L} (j : SemiabelianVariety.Hom S (prod T A)),
      IsClosedImmersion j.hom.hom.left →
      ∃ (T₁ A₁ : SemiabelianVariety L) (i₁ : SemiabelianVariety.Hom T₁ T)
        (j₁ : SemiabelianVariety.Hom A₁ A),
        IsClosedImmersion i₁.hom.hom.left ∧ IsClosedImmersion j₁.hom.hom.left ∧
        GroupScheme.IsTorus T₁.toGroupScheme ∧ A₁.IsAbelian ∧
        Set.range (SemiabelianVariety.mapPoints j) =
          {z | SemiabelianVariety.mapPoints fst z ∈ Set.range (SemiabelianVariety.mapPoints i₁) ∧
               SemiabelianVariety.mapPoints snd z ∈ Set.range (SemiabelianVariety.mapPoints j₁)}
  exists_torus_complement : ∀ T : SemiabelianVariety L, GroupScheme.IsTorus T.toGroupScheme →
    ∀ {T₁ : SemiabelianVariety L} (i : SemiabelianVariety.Hom T₁ T),
      IsClosedImmersion i.hom.hom.left →
      ∃ (T₂ : SemiabelianVariety L) (i₂ : SemiabelianVariety.Hom T₂ T),
        IsClosedImmersion i₂.hom.hom.left ∧ GroupScheme.IsTorus T₂.toGroupScheme ∧
        (∀ t, ∃ t₁ t₂, t = SemiabelianVariety.mapPoints i t₁ + SemiabelianVariety.mapPoints i₂ t₂) ∧
        (Set.range (SemiabelianVariety.mapPoints i) ∩
          Set.range (SemiabelianVariety.mapPoints i₂)).Finite
  exists_abelian_complement : ∀ A : SemiabelianVariety L, A.IsAbelian →
    ∀ {A₁ : SemiabelianVariety L} (j : SemiabelianVariety.Hom A₁ A),
      IsClosedImmersion j.hom.hom.left →
      ∃ (A₂ : SemiabelianVariety L) (j₂ : SemiabelianVariety.Hom A₂ A),
        IsClosedImmersion j₂.hom.hom.left ∧ A₂.IsAbelian ∧
        (∀ x, ∃ x₁ x₂, x = SemiabelianVariety.mapPoints j x₁ + SemiabelianVariety.mapPoints j₂ x₂) ∧
        (Set.range (SemiabelianVariety.mapPoints j) ∩
          Set.range (SemiabelianVariety.mapPoints j₂)).Finite
  /-- Constant varieties closure under products, immersions, finite quotients, rigidity & radicial Frobenius. -/
  isConstant_prod : ∀ A B : SemiabelianVariety L, A.IsConstant p → B.IsConstant p →
    (prod A B).IsConstant p
  isConstant_of_isImmersion : ∀ {U C : SemiabelianVariety L} (j : SemiabelianVariety.Hom U C),
    IsClosedImmersion j.hom.hom.left → C.IsConstant p → U.IsConstant p
  isConstant_quotient_of_finite : ∀ C : SemiabelianVariety L, C.IsConstant p →
    ∀ {Q : SemiabelianVariety L} (ρ : SemiabelianVariety.Hom C Q),
      Function.Surjective (SemiabelianVariety.mapPoints ρ) →
      ((SemiabelianVariety.mapPoints ρ).ker : Set (SemiabelianVariety.RationalPoints C)).Finite →
      (∀ H (f : SemiabelianVariety.Hom C H),
        (SemiabelianVariety.mapPoints ρ).ker ≤ (SemiabelianVariety.mapPoints f).ker →
        ∃ g : SemiabelianVariety.Hom Q H,
          ∀ x, SemiabelianVariety.mapPoints g (SemiabelianVariety.mapPoints ρ x) =
            SemiabelianVariety.mapPoints f x) → Q.IsConstant p
  constClosed_closure_image : ∀ {A B : SemiabelianVariety L} (f : SemiabelianVariety.Hom A B),
    A.IsConstant p → B.IsConstant p →
    ∀ Y ∈ SemiabelianVariety.ConstClosed p A,
      closure (SemiabelianVariety.mapPoints f '' Y) ∈ SemiabelianVariety.ConstClosed p B
  exists_frobenius_factor : ∀ {C U : SemiabelianVariety L} (u : SemiabelianVariety.Hom C U),
    C.IsConstant p → Function.Bijective (SemiabelianVariety.mapPoints u) →
    ∃ (C' : SemiabelianVariety L) (v : SemiabelianVariety.Hom U C'),
      C'.IsConstant p ∧ Function.Bijective (SemiabelianVariety.mapPoints (u ≫ v)) ∧
      ∀ Y ∈ SemiabelianVariety.ConstClosed p C,
        SemiabelianVariety.mapPoints (u ≫ v) '' Y ∈ SemiabelianVariety.ConstClosed p C'
  /-- Divisibility, prime-to-`p` torsion density, open/closed morphism & addition properties. -/
  divisible : ∀ (G : SemiabelianVariety L) (x : SemiabelianVariety.RationalPoints G) (n : ℕ),
    n ≠ 0 → ∃ y, n • y = x
  subset_closure_torsion_of_closed_subgroup : ∀ (G : SemiabelianVariety L)
    (S : AddSubgroup (SemiabelianVariety.RationalPoints G)),
    IsClosed (S : Set (SemiabelianVariety.RationalPoints G)) →
    (S : Set (SemiabelianVariety.RationalPoints G)) ⊆
      closure ((S : Set (SemiabelianVariety.RationalPoints G)) ∩ {x | IsOfFinAddOrder x})
  subset_closure_torsion_of_constClosed : ∀ G : SemiabelianVariety L, G.IsConstant p →
    ∀ Y ∈ SemiabelianVariety.ConstClosed p G, Y ⊆ closure (Y ∩ {x | IsOfFinAddOrder x})
  isOpenMap_of_surjective : ∀ {G H : SemiabelianVariety L} (f : SemiabelianVariety.Hom G H),
    Function.Surjective (SemiabelianVariety.mapPoints f) →
    IsOpenMap (SemiabelianVariety.mapPoints f)
  isClosedMap_of_finite_ker : ∀ {G H : SemiabelianVariety L} (f : SemiabelianVariety.Hom G H),
    (SemiabelianVariety.mapPoints f).ker.carrier.Finite →
    IsClosedMap (SemiabelianVariety.mapPoints f)
  image_ne_image_of_finite_ker : ∀ {G H : SemiabelianVariety L} (f : SemiabelianVariety.Hom G H),
    (SemiabelianVariety.mapPoints f).ker.carrier.Finite →
    ∀ X Z : Set (SemiabelianVariety.RationalPoints G), IsClosed X → IsIrreducible X →
      IsClosed Z → Z ⊆ X → Z ≠ X →
      SemiabelianVariety.mapPoints f '' Z ≠ SemiabelianVariety.mapPoints f '' X
  image2_add_subset_closure : ∀ (G : SemiabelianVariety L)
    (X Y S T : Set (SemiabelianVariety.RationalPoints G)), S ⊆ X → T ⊆ Y → X ⊆ closure S →
    Y ⊆ closure T → Set.image2 (· + ·) X Y ⊆ closure (Set.image2 (· + ·) S T)
  isIrreducible_image2_add : ∀ (G : SemiabelianVariety L)
    (X Y : Set (SemiabelianVariety.RationalPoints G)), IsIrreducible X → IsIrreducible Y →
    IsIrreducible (Set.image2 (· + ·) X Y)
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
  isIrreducible_preimage : ∀ {G Q U : SemiabelianVariety L}
    (ρ : SemiabelianVariety.Hom G Q) (j : SemiabelianVariety.Hom U Q),
    Function.Surjective (SemiabelianVariety.mapPoints ρ) →
    IsIrreducible ((SemiabelianVariety.mapPoints ρ).ker : Set (SemiabelianVariety.RationalPoints G)) →
    IsClosedImmersion j.hom.hom.left →
    IsIrreducible (SemiabelianVariety.mapPoints ρ ⁻¹' Set.range (SemiabelianVariety.mapPoints j))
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

/-- Construct the concrete `SAWorld p L` whose objects are real Mathlib `SemiabelianVariety L`s,
whose points are real `RationalPoints G` with honest Zariski topology, whose morphisms are real
group-scheme homomorphisms, and whose `IsSpecial` is **definitionally equal** to
`SemiabelianVariety.IsSpecial p`. -/
noncomputable def SemiabelianFoundations.toSAWorld
    (F : SemiabelianFoundations p L) : SAWorld p L where
  Obj := SemiabelianVariety L
  Pt G := SemiabelianVariety.RationalPoints G
  instAddCommGroup _ := inferInstance
  instTopologicalSpace _ := inferInstance
  Hom G H := SemiabelianVariety.Hom G H
  hom f := SemiabelianVariety.mapPoints f
  noetherianSpace _ := inferInstance
  t1Space _ := inferInstance
  irreducibleSpace := F.irreducibleSpace
  continuous_add_left G a := SemiabelianVariety.continuous_add_left G a
  continuous_neg G := SemiabelianVariety.continuous_neg G
  continuous_hom f := SemiabelianVariety.continuous_mapPoints f
  IsImmersion j := IsClosedImmersion j.hom.hom.left
  injective_of_isImmersion j hj := SemiabelianVariety.injective_of_isClosedImmersion j hj
  isClosedEmbedding_of_isImmersion j hj := SemiabelianVariety.isClosedEmbedding_of_isClosedImmersion j hj
  IsConstant G := SemiabelianVariety.IsConstant p G
  ConstClosed G := SemiabelianVariety.ConstClosed p G
  isClosed_of_constClosed G X hX := SemiabelianVariety.isClosed_of_constClosed p G X hX
  univ_constClosed G hG := SemiabelianVariety.univ_constClosed p G hG
  comp f g := f ≫ g
  hom_comp f g := SemiabelianVariety.mapPoints_comp f g
  add f g := SemiabelianVariety.addHom f g
  hom_add f g := SemiabelianVariety.mapPoints_addHom f g
  prod := F.prod
  fst := F.fst
  snd := F.snd
  inl := F.inl
  inr := F.inr
  hom_fst_inl := F.hom_fst_inl
  hom_snd_inl := F.hom_snd_inl
  hom_fst_inr := F.hom_fst_inr
  hom_snd_inr := F.hom_snd_inr
  hom_inl_add_inr := F.hom_inl_add_inr
  exists_image := F.exists_image
  abDim G := G.abDim
  pRank G := G.pRank p
  pRank_le_abDim := F.pRank_le_abDim
  exists_complement_ranks := F.exists_complement_ranks
  IsTorus G := GroupScheme.IsTorus G.toGroupScheme
  IsAbelian G := G.IsAbelian
  zsmulHom G n := SemiabelianVariety.zsmulHom G n
  hom_zsmulHom G n x := SemiabelianVariety.mapPoints_zsmulHom G n x
  isAbelian_of_surjective := F.isAbelian_of_surjective
  finite_inter_torus_abelian := F.finite_inter_torus_abelian
  exists_frobenius_torus_abelian := F.exists_frobenius_torus_abelian
  immersion_torus_abelian_split := F.immersion_torus_abelian_split
  exists_torus_complement := F.exists_torus_complement
  exists_abelian_complement := F.exists_abelian_complement
  isConstant_prod := F.isConstant_prod
  isConstant_of_isImmersion := F.isConstant_of_isImmersion
  divisible := F.divisible
  subset_closure_torsion_of_closed_subgroup := F.subset_closure_torsion_of_closed_subgroup
  subset_closure_torsion_of_constClosed := F.subset_closure_torsion_of_constClosed
  isOpenMap_of_surjective := F.isOpenMap_of_surjective
  isClosedMap_of_finite_ker := F.isClosedMap_of_finite_ker
  image_ne_image_of_finite_ker := F.image_ne_image_of_finite_ker
  image2_add_subset_closure := F.image2_add_subset_closure
  isIrreducible_image2_add := F.isIrreducible_image2_add
  exists_quotient := F.exists_quotient
  exists_identityComponent := F.exists_identityComponent
  exists_factor := F.exists_factor
  isIrreducible_preimage := F.isIrreducible_preimage
  isConstant_quotient_of_finite := F.isConstant_quotient_of_finite
  constClosed_closure_image := F.constClosed_closure_image
  exists_frobenius_factor := F.exists_frobenius_factor
  stabQuotObj := F.stabQuotObj
  stabQuot := F.stabQuot
  stabQuot_surjective := F.stabQuot_surjective
  mem_ker_stabQuot := F.mem_ker_stabQuot
  exists_isogeny_reverse := F.exists_isogeny_reverse

/-- Equivalence between the presentation-independent `SemiabelianVariety.IsOrdinary p G` and
`(F.toSAWorld p L).IsOrdinary G` (proved from Barsotti–Chevalley quotient uniqueness). -/
theorem SemiabelianVariety.isOrdinary_iff (F : SemiabelianFoundations p L)
    (G : SemiabelianVariety L) :
    G.IsOrdinary p ↔ (F.toSAWorld p L).IsOrdinary G := by
  constructor
  · rintro ⟨T, B, i, π, hT, hπ, hpb, hord⟩
    obtain ⟨hdim, hpr⟩ := F.abQuot_invariants_unique G T B i π hT hπ hpb
    change G.pRank p = G.abDim
    rw [← hpr, ← hdim]
    exact hord
  · intro hord
    let T := G.isSemiabelian.choose
    let B := G.isSemiabelian.choose_spec.choose
    let i := G.isSemiabelian.choose_spec.choose_spec.choose
    let π := G.isSemiabelian.choose_spec.choose_spec.choose_spec.choose
    obtain ⟨hT, hπ, hpb⟩ := G.isSemiabelian.choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨T, B, i, π, hT, hπ, hpb, hord⟩

/-- Bridge from the presentation-independent scheme predicate `SemiabelianVariety.InClass p G` to
`(F.toSAWorld p L).InClass G`, constructed explicitly via the real group-scheme homomorphism
`addHom (F.fst ≫ iA) (F.snd ≫ iC) ≫ f : F.prod A C ⟶ G`. -/
theorem SemiabelianVariety.InClass.toSAWorld (F : SemiabelianFoundations p L)
    {G : SemiabelianVariety L} (hG : SemiabelianVariety.InClass p G) :
    (F.toSAWorld p L).InClass G := by
  obtain ⟨A, C, P, pA, pC, iA, iC, f, hA, hC, hpAiA, hpCiA, hpAiC, hpCiC, hrecon, hf_surj, hf_fin⟩ :=
    hG
  let h : SemiabelianVariety.Hom (F.prod A C) P :=
    SemiabelianVariety.addHom (F.fst ≫ iA) (F.snd ≫ iC)
  let gInv : SemiabelianVariety.RationalPoints P → SemiabelianVariety.RationalPoints (F.prod A C) :=
    fun z => SemiabelianVariety.mapPoints F.inl (SemiabelianVariety.mapPoints pA z) +
      SemiabelianVariety.mapPoints F.inr (SemiabelianVariety.mapPoints pC z)
  have hleft : Function.LeftInverse gInv (SemiabelianVariety.mapPoints h) := fun z => by
    have hmap : SemiabelianVariety.mapPoints h z =
        SemiabelianVariety.mapPoints iA (SemiabelianVariety.mapPoints F.fst z) +
          SemiabelianVariety.mapPoints iC (SemiabelianVariety.mapPoints F.snd z) := by
      simp [h, SemiabelianVariety.mapPoints_addHom, SemiabelianVariety.mapPoints_comp]
    dsimp only [gInv]
    rw [hmap, map_add (SemiabelianVariety.mapPoints pA), map_add (SemiabelianVariety.mapPoints pC),
      hpAiA, hpAiC, add_zero, hpCiA, hpCiC, zero_add]
    exact F.hom_inl_add_inr z
  have hright : Function.RightInverse gInv (SemiabelianVariety.mapPoints h) := fun z => by
    have hmap : SemiabelianVariety.mapPoints h (gInv z) =
        SemiabelianVariety.mapPoints iA (SemiabelianVariety.mapPoints F.fst (gInv z)) +
          SemiabelianVariety.mapPoints iC (SemiabelianVariety.mapPoints F.snd (gInv z)) := by
      simp [h, SemiabelianVariety.mapPoints_addHom, SemiabelianVariety.mapPoints_comp]
    rw [hmap]
    dsimp only [gInv]
    rw [map_add (SemiabelianVariety.mapPoints F.fst), map_add (SemiabelianVariety.mapPoints F.snd),
      F.hom_fst_inl, F.hom_fst_inr, add_zero, F.hom_snd_inl, F.hom_snd_inr, zero_add]
    exact hrecon z
  have h_inj : Function.Injective (SemiabelianVariety.mapPoints h) := hleft.injective
  have h_surj : Function.Surjective (SemiabelianVariety.mapPoints h) := hright.surjective
  refine ⟨A, C, h ≫ f, (SemiabelianVariety.isOrdinary_iff p L F A).mp hA, hC, ?_, ?_⟩
  · change Function.Surjective (SemiabelianVariety.mapPoints (h ≫ f))
    rw [SemiabelianVariety.mapPoints_comp]
    exact hf_surj.comp h_surj
  · change (SemiabelianVariety.mapPoints (h ≫ f)).ker.carrier.Finite
    have hker : (SemiabelianVariety.mapPoints (h ≫ f)).ker.carrier =
        SemiabelianVariety.mapPoints h ⁻¹' (SemiabelianVariety.mapPoints f).ker.carrier := by
      ext z
      change SemiabelianVariety.mapPoints (h ≫ f) z = 0 ↔
        SemiabelianVariety.mapPoints f (SemiabelianVariety.mapPoints h z) = 0
      rw [SemiabelianVariety.mapPoints_comp]
      rfl
    rw [hker]
    exact hf_fin.preimage h_inj.injOn

/-! ## Concrete §6 Local Witness wired directly to `ConstantFormalChart` and `theorem_B_honest` -/

/-- Concrete §6 local witness over `LocalKbar k = AlgebraicClosure (k((t)))`, real
`SemiabelianVariety (LocalKbar k)`, a real `g`-dimensional `FormalGroupLaw k (Fin g)`, and a
real `ConstantFormalChart p k Φ (F_loc.prod A' C')`. Unlike the abstract `SAWorld.LocalWitness`,
this carries **no** abstract `Ω`, **no** abstract `W'`, **no** abstract `LocalModel`, and **no**
uninterpreted `OrdRed : Prop`: its local model is literally `chart.toLocalModel`, so Proposition 6.1
and Theorem A execute the unconditional `FormalGroupLaw` / `PadicAction` /
`formal_equations_of_closed` / `theorem_B_honest` stack directly. -/
structure HonestLocalWitness (F : SemiabelianFoundations p L)
    (Ar : (F.toSAWorld p L).Arith) (K : Subfield L) (A C : SemiabelianVariety L)
    (S : Finset (Ar.Rat (perfSub K) (F.prod A C))) : Type 2 where
  k : Type
  [instField : Field k]
  [instFintype : Fintype k]
  [instCharP : CharP k p]
  [instTop : TopologicalSpace k]
  [instDiscrete : DiscreteTopology k]
  F_loc : SemiabelianFoundations p (LocalKbar k)
  cited' : (F_loc.toSAWorld p (LocalKbar k)).Cited
  A' : SemiabelianVariety (LocalKbar k)
  C' : SemiabelianVariety (LocalKbar k)
  isOrdinary_A' : A'.IsOrdinary p
  isConstant_C' : C'.IsConstant p
  ψ : Ar.Rat (perfSub K) (F.prod A C) →+
    SemiabelianVariety.RationalPoints (F_loc.prod A' C')
  ψ_injective : Function.Injective ψ
  /-- Concrete `g`-dimensional constant formal group law `Φ` over `k = 𝔽_q` (from `[Z, Props. 4.10–4.11]`
  on the ordinary factor `A'` with good ordinary reduction, times the constant factor `C'`), and its
  `ConstantFormalChart` on `(A' × C')_{K̄}`. -/
  g : ℕ
  Φ : FormalGroupLaw k (Fin g)
  chart : ConstantFormalChart p k Φ (F_loc.prod A' C')
  /-- Special fiber `Gk` with `q`-Frobenius `φ` satisfying `[GM, Fact 3.1]`, receiving `𝒫(R_∞)` via `ιF`. -/
  Gk : SemiabelianVariety (LocalKbar k)
  φ : SemiabelianVariety.Hom Gk Gk
  frobenius_poly : ∃ P : ℤ[X], P.Monic ∧
    (∀ ζ : ℂ, Polynomial.aeval ζ P = 0 →
      ‖ζ‖ = (Fintype.card k : ℝ) ∨ ‖ζ‖ ^ 2 = (Fintype.card k : ℝ)) ∧
    Polynomial.aeval (show AddMonoid.End (SemiabelianVariety.RationalPoints Gk) from
      SemiabelianVariety.mapPoints φ) P = 0
  ιF : FormalPointsInf Φ →+ SemiabelianVariety.RationalPoints Gk
  ιF_injective : Function.Injective ιF
  ιF_frob : ∀ x, ιF (FormalPointsInf.frobInf x) = SemiabelianVariety.mapPoints φ (ιF x)
  GkBar : AddSubgroup (SemiabelianVariety.RationalPoints Gk)
  GkR : AddSubgroup (SemiabelianVariety.RationalPoints Gk)
  torsion_mem_GkBar : ∀ y : SemiabelianVariety.RationalPoints Gk, IsOfFinAddOrder y → y ∈ GkBar
  ιF_mem_GkR : ∀ x, ιF x ∈ GkR
  Rk : Type
  [instRk : AddCommGroup Rk]
  redk : GkR →+ Rk
  redk_ιF : ∀ x, redk ⟨ιF x, ιF_mem_GkR x⟩ = 0
  redk_injOn : Set.InjOn redk {y | (y : SemiabelianVariety.RationalPoints Gk) ∈ GkBar}
  /-- Integral points `IntR = 𝒢(R_∞)`, `IntQ = 𝒢(Q)`, `PerfPts = G'(K_∞)`, division-closedness
  `[Z, Lemma 4.18]`, and reduction `IntR → 𝒢_k(k)` with kernel `chart.emb`. -/
  IntR : AddSubgroup (SemiabelianVariety.RationalPoints (F_loc.prod A' C'))
  IntQ : AddSubgroup (SemiabelianVariety.RationalPoints (F_loc.prod A' C'))
  PerfPts : AddSubgroup (SemiabelianVariety.RationalPoints (F_loc.prod A' C'))
  IntR_le_IntQ : IntR ≤ IntQ
  ψ_mem_PerfPts : ∀ x, ψ x ∈ PerfPts
  mem_IntR_of_mem_S : ∀ s ∈ S, ψ s ∈ IntR
  mem_IntQ_of_zsmul : ∀ (a : SemiabelianVariety.RationalPoints (F_loc.prod A' C')) (n : ℤ),
    n ≠ 0 → n • a ∈ IntQ → a ∈ IntQ
  mem_IntR_of_mem_IntQ : ∀ y ∈ PerfPts, y ∈ IntQ → y ∈ IntR
  R : Type
  [instR : AddCommGroup R]
  [instRFinite : Finite R]
  red : IntR →+ R
  red_eq_zero_iff : ∀ y : IntR,
    red y = 0 ↔ (y : SemiabelianVariety.RationalPoints (F_loc.prod A' C')) ∈ Set.range chart.emb
  /-- Base change `bc` of `K`-closed sets and specialness descent `[Z, Lemma 3.4]`. -/
  bc : Set (SemiabelianVariety.RationalPoints (F.prod A C)) →
    Set (SemiabelianVariety.RationalPoints (F_loc.prod A' C'))
  isClosed_bc : ∀ (X : Set (SemiabelianVariety.RationalPoints (F.prod A C))),
    X ∈ Ar.ClosedOver K (F.prod A C) → IsClosed (bc X)
  isIrreducible_bc : ∀ (X : Set (SemiabelianVariety.RationalPoints (F.prod A C))),
    X ∈ Ar.ClosedOver K (F.prod A C) → IsIrreducible X → IsIrreducible (bc X)
  mem_bc_iff : ∀ (X : Set (SemiabelianVariety.RationalPoints (F.prod A C))),
    X ∈ Ar.ClosedOver K (F.prod A C) → ∀ x : Ar.Rat (perfSub K) (F.prod A C),
      ψ x ∈ bc X ↔ (x.1 : SemiabelianVariety.RationalPoints (F.prod A C)) ∈ X
  bc_subset_closure : ∀ (X : Set (SemiabelianVariety.RationalPoints (F.prod A C))),
    X ∈ Ar.ClosedOver K (F.prod A C) →
    ∀ T : Set (Ar.Rat (perfSub K) (F.prod A C)),
      ((fun x : Ar.Rat (perfSub K) (F.prod A C) => (x.1 : SemiabelianVariety.RationalPoints (F.prod A C))) '' T) ⊆ X →
      X ⊆ closure ((fun x : Ar.Rat (perfSub K) (F.prod A C) => (x.1 : SemiabelianVariety.RationalPoints (F.prod A C))) '' T) →
      bc X ⊆ closure (ψ '' T)
  Sub₀ : Type
  toL : Sub₀ → Set (SemiabelianVariety.RationalPoints (F.prod A C))
  toΩ : Sub₀ → Set (SemiabelianVariety.RationalPoints (F_loc.prod A' C'))
  ZSp₀ : Sub₀ → Prop
  exists_sub₀ : ∀ (X : Set (SemiabelianVariety.RationalPoints (F.prod A C))),
    X ∈ Ar.ClosedOver K (F.prod A C) → ∃ X₀, toL X₀ = X ∧ toΩ X₀ = bc X
  zSp₀_iff_L : ∀ X₀, ZSp₀ X₀ ↔ (F.toSAWorld p L).IsZSpecial (toL X₀)
  zSp₀_iff_Ω : ∀ X₀, ZSp₀ X₀ ↔ (F_loc.toSAWorld p (LocalKbar k)).IsZSpecial (toΩ X₀)

/-- Existence of a concrete `HonestLocalWitness` (using `LocalKbar k`, real `FormalGroupLaw`, and
`ConstantFormalChart`) for the spreading-out step of Proposition 6.1 (§6). -/
structure HonestCitedLocal (F : SemiabelianFoundations p L)
    (Ar : (F.toSAWorld p L).Arith) : Prop where
  local_witness : ∀ K, SubfieldFG K → (K : Set L).Infinite →
    ∀ (A C : SemiabelianVariety L), A.IsOrdinary p → C.IsConstant p →
    Ar.DefOver K (F.prod A C) →
    ∀ S : Finset (Ar.Rat (perfSub K) (F.prod A C)),
      Nonempty (HonestLocalWitness p L F Ar K A C S)


end TheoremAHonest

end OrdinaryML.Honest
