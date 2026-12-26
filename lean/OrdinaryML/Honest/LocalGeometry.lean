-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import OrdinaryML.Honest.InvariantLocal
/-! # Products and Ziegler specialness on a single local group -/
@[expose] public section

namespace OrdinaryML.Honest
open SemiabelianVariety Set

/-- The only product structure needed on the local fibre. -/
structure LocalProducts (L : Type) [Field L] where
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

/-- Quotients by the scheme-theoretic stabilizer [Z, §3]. We take a
single representative of the quotient per translation orbit of closed
sets. A translate has exactly the same stabilizer functor. -/
structure StabilizerQuotients {L : Type} [Field L] (G : SemiabelianVariety L) where
  quotient : Set G.RationalPoints → Σ H : SemiabelianVariety L, Hom G H
  surj : ∀ X, IsClosed X → Function.Surjective (mapPoints (quotient X).2)
  kernel : ∀ X, IsClosed X → ∀ g, mapPoints (quotient X).2 g = 0 ↔ (g + ·) '' X = X
  same : ∀ a X, quotient ((a + ·) '' X) = quotient X

/-- Definition 3.1 of [Z], with the quotient fixed before asking for
a presentation by a constant subvariety. -/
def ZImage (p : ℕ) [Fact p.Prime] {L : Type} [Field L]
    {G : SemiabelianVariety L} (Q : StabilizerQuotients G) (X : Set G.RationalPoints) : Prop :=
  IsIrreducible X ∧
    ∃ (B : SemiabelianVariety L) (Y : Set B.RationalPoints)
      (h : Hom B (Q.quotient X).1) (b : (Q.quotient X).1.RationalPoints),
      B.IsConstant p ∧ Y ∈ ConstClosed p B ∧ (mapPoints h).ker.carrier.Finite ∧
        mapPoints (Q.quotient X).2 '' X = (b + ·) '' (mapPoints h '' Y)

theorem ZImage.translate {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
    {G : SemiabelianVariety L} {Q : StabilizerQuotients G} (a : G.RationalPoints)
    {X : Set G.RationalPoints} (hs : ZImage p Q X) : ZImage p Q ((a + ·) '' X) := by
  obtain ⟨hi, B, Y, h, b, hb, hy, hfin, he⟩ := hs
  unfold ZImage
  rw [Q.same]
  let f := mapPoints (Q.quotient X).2
  refine ⟨hi.image _ (SemiabelianVariety.continuous_add_left G a).continuousOn,
    B, Y, h, f a + b, hb, hy, hfin, ?_⟩
  have e : f '' ((a + ·) '' X) = (f a + ·) '' (f '' X) := by
    simp only [image_image, map_add]
  change f '' X = _ at he
  change f '' ((a + ·) '' X) = _
  rw [e, he, image_image]
  simp only [add_assoc]

end OrdinaryML.Honest
