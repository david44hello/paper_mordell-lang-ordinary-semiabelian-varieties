-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.LocalGeometry
public import OrdinaryML.Honest.ModelCompletion

/-! # Comparing the same closed subscheme over two algebraically closed fields -/
@[expose] public section
open CategoryTheory AlgebraicGeometry
namespace OrdinaryML.Honest
open SemiabelianVariety

variable {K L E : Type} [Field K] [Field L] [Field E] [IsAlgClosed L] [IsAlgClosed E]
    {p : ℕ} [Fact p.Prime]

/-- Choose an extension of the specified field embedding to an algebraic closure. -/
noncomputable def extendEmbedding (f : K →+* L) : AlgebraicClosure K →+* L :=
  let _ := f.toAlgebra
  (IsAlgClosed.lift (R := K) (S := AlgebraicClosure K) (M := L)).toRingHom

theorem extends_field (f : K →+* L) (x : K) :
    extendEmbedding f (algebraMap K (AlgebraicClosure K) x) = f x := by
  let _ := f.toAlgebra
  exact (IsAlgClosed.lift (R := K) (S := AlgebraicClosure K) (M := L)).commutes x

/-- Under the chosen base-change isomorphism, pull back a closed set
on the source scheme and take its geometric points. -/
noncomputable def extendClosed {G : SemiabelianVariety (AlgebraicClosure K)}
    {A : SemiabelianVariety L} {f : K →+* L}
    (i : GroupScheme.baseChange (extendEmbedding f) G.toGroupScheme ≅ A.toGroupScheme)
    (Z : Set G.toGroupScheme.X.left) : Set A.RationalPoints :=
  {x | modelPoint i x (IsLocalRing.closedPoint L) ∈ Z}

/-- [Z, Lemma 3.4, p. 113] for a single extension, stated for a chosen
scheme-theoretic stabilizer quotient on each side. -/
structure ZExtension (p : ℕ) [Fact p.Prime] (f : K →+* L)
    {G : SemiabelianVariety (AlgebraicClosure K)} (Q : StabilizerQuotients G)
    (A : SemiabelianVariety L) (special : Set A.RationalPoints → Prop) where
  iso : GroupScheme.baseChange (extendEmbedding f) G.toGroupScheme ≅ A.toGroupScheme
  lemma34 : ∀ Z : Set G.toGroupScheme.X.left, IsClosed Z →
    IsIrreducible (pointToScheme (G := G) ⁻¹' Z) →
      (ZImage p Q (pointToScheme (G := G) ⁻¹' Z) ↔
        special (extendClosed (G := G) (A := A) (f := f) iso Z))

/-- A common object and the two descriptions of the given closed sets
as its pullbacks. The supplied isomorphisms have the specified source. -/
structure CommonFibre (p : ℕ) [Fact p.Prime] (f : K →+* L) (g : K →+* E)
    {A : SemiabelianVariety L} {B : SemiabelianVariety E}
    (X : Set A.RationalPoints) (Y : Set B.RationalPoints)
    (P : Set A.RationalPoints → Prop) (Q : Set B.RationalPoints → Prop) where
  G : SemiabelianVariety (AlgebraicClosure K)
  quotients : StabilizerQuotients G
  Z : Set G.toGroupScheme.X.left
  closed : IsClosed Z
  irred : IsIrreducible (pointToScheme (G := G) ⁻¹' Z)
  original : ZExtension p f quotients A P
  localField : ZExtension p g quotients B Q
  left : X = extendClosed (G := G) (A := A) (f := f) original.iso Z
  right : Y = extendClosed (G := G) (A := B) (f := g) localField.iso Z

theorem CommonFibre.transfer {f : K →+* L} {g : K →+* E}
    {A : SemiabelianVariety L} {B : SemiabelianVariety E}
    {X : Set A.RationalPoints} {Y : Set B.RationalPoints}
    {P : Set A.RationalPoints → Prop} {Q : Set B.RationalPoints → Prop}
    (U : CommonFibre p f g X Y P Q) : Q Y → P X := by
  intro h
  exact (congrArg P U.left).mpr ((U.original.lemma34 U.Z U.closed U.irred).mp
    ((U.localField.lemma34 U.Z U.closed U.irred).mpr ((congrArg Q U.right).mp h)))

end OrdinaryML.Honest
