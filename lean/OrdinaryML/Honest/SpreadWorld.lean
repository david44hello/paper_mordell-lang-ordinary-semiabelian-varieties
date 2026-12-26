-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import OrdinaryML.Honest.WorldDefs
public import OrdinaryML.Honest.AffineDensity
public import OrdinaryML.Honest.FibreCoordinates
public import OrdinaryML.Honest.TwoFactors
public import OrdinaryML.Honest.GeometricExtension

/-!
# Geometric comparison after a place has been selected

The point homomorphism and its properties are proved in TwoFactors.
Here the geometric inputs are the base change of subvarieties and the
specialness criterion on this product.
-/
@[expose] public section
namespace OrdinaryML.Honest
open SemiabelianVariety
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L]
    {E : Type} [Field E] [IsAlgClosed E]
    {K : Subfield L} {H : SemiabelianVariety L} {G : SemiabelianVariety E}

structure AtArc (p : ℕ) [Fact p.Prime] (V : FieldModel H)
    (special : Set H.RationalPoints → Prop) (e : perfSub K →+* E)
    (ψ : V.rational (perfSub K) →+ G.RationalPoints) where
  quotients : StabilizerQuotients G
  /-- Ziegler's invariant-set criterion for this product. -/
  invariant : ∀ (S : AddSubgroup (RationalPoints G))
    (f : S →+ S) (P : Polynomial ℤ),
    IsGoodPoly P → Polynomial.aeval (show AddMonoid.End S from f) P = 0 →
    ∀ X : Set (RationalPoints G), IsClosed X → IsIrreducible X →
      ∀ T : Set S, Subtype.val '' T ⊆ X → X ⊆ closure (Subtype.val '' T) →
        f '' T ⊆ T → ZImage p quotients X
  /-- Base change of closed subvarieties along the field maps. -/
  bc : Set (RationalPoints H) → Set (RationalPoints G)
  isClosed_bc : ∀ (X : Set (RationalPoints H)), X ∈ V.closedOver K → IsClosed (bc X)
  isIrreducible_bc : ∀ (X : Set (RationalPoints H)), X ∈ V.closedOver K → IsIrreducible X → IsIrreducible (bc X)
  mem_bc_iff : ∀ (X : Set (RationalPoints H)), X ∈ V.closedOver K → ∀ x : V.rational (perfSub K),
    ψ x ∈ bc X ↔ x.val ∈ X
  /-- Ordinary affine open charts after base change. The only condition on
  principal opens concerns the original reduced variety. -/
  atlas : let _ := e.toAlgebra
    ∀ (X : Set (RationalPoints H)), X ∈ V.closedOver K →
      HasAffineCover (P := RationalPoints H)
        (G := G) (perfSub K)
        (fun x : V.rational (perfSub K) => (x.val : RationalPoints H)) ψ X (bc X)
  /-- [Z, Lemma 3.4] on each of the two extensions of the algebraic
  closure of K. -/
  comparison : ∀ (X : Set (RationalPoints H)), X ∈ V.closedOver K → IsIrreducible X →
    Nonempty (CommonFibre p K.subtype
      (e.comp (Subfield.inclusion (show K ≤ perfSub K from fun z hz =>
        (perfectClosure K L).algebraMap_mem ⟨z, hz⟩))) X (bc X)
      special (ZImage p quotients))

namespace AtArc
variable {V : FieldModel H} {special : Set H.RationalPoints → Prop} {e : perfSub K →+* E}
    {ψ : V.rational (perfSub K) →+ G.RationalPoints} (t : AtArc p V special e ψ)

theorem criterion : InvariantCriterion (RationalPoints G)
    (ZImage p t.quotients) :=
  ⟨SemiabelianVariety.continuous_add_left _, fun a _ h => ZImage.translate a h, t.invariant⟩

include t in
theorem density (X : Set (RationalPoints H)) (hX : X ∈ V.closedOver K)
    (T : Set (V.rational (perfSub K)))
    (ht : (fun t : V.rational (perfSub K) => (t.val : RationalPoints H)) '' T ⊆ X)
    (hd : X ⊆ closure ((fun t : V.rational (perfSub K) =>
      (t.val : RationalPoints H)) '' T)) : t.bc X ⊆ closure (ψ '' T) := by
  let _ := e.toAlgebra
  exact (t.atlas X hX).transfer ht hd

end AtArc
end OrdinaryML.Honest
