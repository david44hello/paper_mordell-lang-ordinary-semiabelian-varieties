-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Proofs.Bridges

/-!
# Lemma 5.1, base change: from [Z Lemma 3.4] (`BaseChange.zSpecial_iff`) and
`Cited.zSpecial_iff_special` in both worlds; `closure (pt '' X)` is irreducible and closed.
-/

open Polynomial

namespace OrdinaryML

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]

public theorem lemma_5_1_baseChange_proof {L' : Type} [Field L'] [IsAlgClosed L'] [CharP L' p]
    (W : SAWorld p L) (W' : SAWorld p L') (hW : W.Cited) (hW' : W'.Cited)
    (β : W.BaseChange W') (G : W.Obj)
    (X : Set (W.Pt G)) (hX : IsClosed X) (hXi : IsIrreducible X) :
    W.IsSpecial X ↔ W'.IsSpecial (closure (β.pt G '' X)) := by
  have hcl : IsClosed (closure (β.pt G '' X)) := isClosed_closure
  have hirr : IsIrreducible (closure (β.pt G '' X)) :=
    (hXi.image _ (β.continuous_pt G).continuousOn).closure
  rw [← hW.zSpecial_iff_special G X hX hXi, β.zSpecial_iff G X hX hXi,
    hW'.zSpecial_iff_special _ _ hcl hirr]

end OrdinaryML
