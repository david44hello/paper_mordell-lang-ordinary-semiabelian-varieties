-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.CommonSpread
public import OrdinaryML.Honest.SpreadWorld
public import OrdinaryML.Honest.Arithmetic

/-!
# Individual spreading inputs and geometry at a good place

The descent of each projection and of its finitely many values is over
a single coefficient field. The hypotheses about base change and
completions apply after the two independent choices have been assembled.
-/
@[expose] public section
namespace OrdinaryML.Honest
open SemiabelianVariety

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]

/-- Finite presentation descent for one group, one morphism into it
and sections representing a finite list of its values [Stacks, Tags
01ZB, 01ZM]. The last predicate restricts to the good ordinary locus
[Z, proof of Prop. 4.19, p. 122] or asks for a constant model. -/
def SingleSpread (D : Descent L)
    (eligible : SemiabelianVariety L → Prop)
    (good : ∀ {R : Type} [CommRing R], GroupScheme R → Prop) : Prop :=
  ∀ K (hK : SubfieldFG K), (K : Set L).Infinite →
    ∀ (H A : SemiabelianVariety L) (f : Hom H A), eligible A →
    ∀ (h : (D.model H).D ≤ K) (S : Finset ((D.model H).rational (perfSub K))),
    ∃ (s : Finset L) (O : FactorSpread (FunctionRing.adjoin p hK s).j A
        (fun d : S => mapPoints f d.val.val)), good O.model ∧ O.Projection (D.model H) h f

/-- Inputs at a good place. Only the single arc constructed for
the chosen common chart occurs in these conditions. -/
structure HonestCitedLocal (F : SemiabelianFoundations p L) (D : Descent L) : Prop where
  ordinary : SingleSpread p L D (IsOrdinary p) (GoodOrdinaryOver p)
  constant : SingleSpread p L D (IsConstant p) (ConstantOver p)
  smooth : ∀ {K : Subfield L} (U : FunctionRing p K), Nonempty (FunctionRing.SmoothLocus U)
  /-- The groups over the local algebraic closure and their valuation rings. -/
  points : ∀ {K : Subfield L} {A C : SemiabelianVariety L} {S}
    (q : TwoFactors F.toGroupFacts K A C (D.model (F.prod A C)) S), Nonempty (LocalFactors q)
  /-- Coordinates for a model with good ordinary reduction times a
  constant model, with the one-slope comparison stated on laws. -/
  completion : ∀ {K : Subfield L} {A C : SemiabelianVariety L} {S}
    {q : TwoFactors F.toGroupFacts K A C (D.model (F.prod A C)) S}
    (w : LocalFactors q), q.OrdinaryReduction →
    Nonempty (FibreCoordinates p q.k w.B w.N.G w.R.G w.N.I w.R.I q.ρ q.O.model
      w.N.fibre.iso w.N.levels)
  /-- Base change of closed sets, local invariant criterion and
  comparison of specialness on this product. -/
  geometry : ∀ {K : Subfield L} {A C : SemiabelianVariety L} {S}
    {q : TwoFactors F.toGroupFacts K A C (D.model (F.prod A C)) S}
    (w : LocalFactors q), Nonempty (AtArc p (D.model (F.prod A C))
      ((F.toSAWorld p L).IsZSpecial (G := F.prod A C)) q.arc.e w.ψ)

variable {p L}

theorem HonestCitedLocal.spread {F : SemiabelianFoundations p L}
    {D : Descent L} (h : HonestCitedLocal p L F D) :
    ∀ K, SubfieldFG K → (K : Set L).Infinite →
    ∀ (A C : SemiabelianVariety L), A.IsOrdinary p → C.IsConstant p →
    (D.model (F.prod A C)).D ≤ K →
    ∀ S : Finset ((D.model (F.prod A C)).rational (perfSub K)),
      Nonempty (TwoFactors F.toGroupFacts K A C (D.model (F.prod A C)) S) := by
  classical
  intro K hK hi A C ha hc hd S
  obtain ⟨s, O, ho, hf⟩ := h.ordinary K hK hi (F.prod A C) A F.fst ha hd S
  obtain ⟨t, T, ht, hg⟩ := h.constant K hK hi (F.prod A C) C F.snd hc hd S
  obtain ⟨W⟩ := h.smooth (FunctionRing.adjoin p hK (s ∪ t))
  exact ⟨⟨hd, _, _, O, T, ho, ht, hf, hg, FunctionRing.assemble p hK s t O T W⟩⟩

end OrdinaryML.Honest
