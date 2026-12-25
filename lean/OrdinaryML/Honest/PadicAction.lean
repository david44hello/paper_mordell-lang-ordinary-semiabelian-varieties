-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.FormalGroupLaw

/-!
# Continuity of the `ℤ_p`-Module Action on `𝒫(R_∞)` (§3.1)

Core `ℤ_p`-module definitions (`smulR`, `instModulePadicIntR`, `instModulePadicIntInf`,
`FormalPointsInf.PR`) and `continuous_smulR` are consolidated in `OrdinaryML.Honest.RegistryDefs`.
This module proves `ofR_smul` and `continuous_coord_smul_inf`.
-/

@[expose] public section

open scoped PowerSeries.WithPiTopology

namespace OrdinaryML.Honest

section PadicModule

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
variable [TopologicalSpace k] [DiscreteTopology k] {g : ℕ}
variable {Φ : FormalGroupLaw k (Fin g)}

/-- `ofR : 𝒫(R) → 𝒫(R_∞)` is `ℤ_[p]`-linear. -/
lemma ofR_smul [Fintype k] (a : ℤ_[p]) (x : FormalPointsR Φ) :
    FormalPointsInf.ofR (a • x) = a • FormalPointsInf.ofR x := rfl

theorem continuous_coord_smul_inf [Fintype k] (x : FormalPointsInf Φ)
    (hx : x ∈ FormalPointsInf.PR Φ) :
    Continuous fun a : ℤ_[p] => FormalPointsInf.coord (a • x) := by
  obtain ⟨z, rfl⟩ := hx
  have hfun : (fun a : ℤ_[p] => FormalPointsInf.coord (a • FormalPointsInf.ofR z)) =
      fun a : ℤ_[p] => (smulR a z).val := by
    funext a
    rw [← ofR_smul, FormalPointsInf.coord_ofR]
    rfl
  rw [hfun]
  exact continuous_smulR (p := p) z

end PadicModule

end OrdinaryML.Honest
