-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- `FormalGroupLaw` structure and `assocLeftFam`/`assocRightFam`/`hasSubst_*` adapted from
-- Michael Stoll's `ChabautyColeman.FormalGroupLaw` (Apache 2.0).
module

public import OrdinaryML.Honest.RegistryDefs
public import OrdinaryML.Proofs.Series

/-!
# Lemmas for Multidimensional Formal Group Laws and Direct-Limit Formal Points

Core definitions (`FormalGroupLaw`, `FormalPointsR`, `frobR`, `FormalPointsInf`, `ofR`, `frobInf`,
`coord`, `levCoord`) are consolidated in `OrdinaryML.Honest.RegistryDefs`. This module proves the
remaining helper lemmas (`ofR_injective`, `frobInf_ofR`, `coord_ofR`, `coord_zero`, `levCoord_zero`,
`levCoord_succ`, `levCoord_frob`).
-/

@[expose] public section

namespace OrdinaryML.Honest

section DirectLimit

variable {k : Type} [Field k] [Fintype k] {g : ℕ} {Φ : FormalGroupLaw k (Fin g)}

namespace FormalPointsInf

theorem ofR_injective : Function.Injective (ofR (Φ := Φ)) := by
  intro x y h
  change mk 0 x = mk 0 y at h
  exact mk_eq_iff.mp h

lemma frobInf_ofR (z : FormalPointsR Φ) : frobInf (ofR z) = ofR (FormalPointsR.frobR Φ z) := rfl

lemma coord_ofR (z : FormalPointsR Φ) : coord (ofR z) = z.val := by
  classical
  have h : ofR z ∈ ofR.range := ⟨z, rfl⟩
  simp only [coord, h, ↓reduceDIte]
  have heq : h.choose = z := ofR_injective h.choose_spec
  rw [heq]

lemma coord_zero : coord (0 : FormalPointsInf Φ) = 0 := by
  have h0 : (0 : FormalPointsInf Φ) = ofR 0 := rfl
  rw [h0, coord_ofR]
  rfl

lemma levCoord_zero (x : FormalPointsInf Φ) : levCoord 0 x = coord x := rfl

lemma levCoord_succ (n : ℕ) (x : FormalPointsInf Φ) (hx : (⇑(frobInf (Φ := Φ)))^[n] x ∈ ofR.range) :
    levCoord (n + 1) x =
      fun i => PowerSeries.expand (Fintype.card k) Fintype.card_ne_zero (levCoord n x i) := by
  obtain ⟨z, hz⟩ := hx
  unfold levCoord
  rw [Function.iterate_succ_apply', ← hz, frobInf_ofR, coord_ofR, coord_ofR]
  funext i
  exact (FiniteField.PowerSeries.expand_card (z.val i)).symm

lemma levCoord_frob (n : ℕ) (x : FormalPointsInf Φ) (hx : (⇑(frobInf (Φ := Φ)))^[n] x ∈ ofR.range) :
    levCoord n (frobInf x) = fun i => levCoord n x i ^ Fintype.card k := by
  obtain ⟨z, hz⟩ := hx
  unfold levCoord
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', ← hz, frobInf_ofR,
    coord_ofR, coord_ofR]
  rfl

end FormalPointsInf

end DirectLimit

end OrdinaryML.Honest
