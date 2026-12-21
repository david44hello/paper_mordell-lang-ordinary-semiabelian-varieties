-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import OrdinaryML.Proofs.AlgebraicTuple

open IntermediateField

namespace OrdinaryML

/-- The degree bound for one element algebraic over the perfect `K`, in any algebraically closed
`L`: the one-coordinate case of `tuple_degree_le_orbit`. -/
public theorem sec7_1_perfect_degree_proof {K L : Type*} [Field K] [PerfectField K] [Field L]
    [IsAlgClosed L] [Algebra K L] (x : L) (hx : IsAlgebraic K x) (b : ℕ)
    (hb : (Set.range fun σ : L ≃ₐ[K] L => σ x).encard ≤ b) :
    Module.finrank K K⟮x⟯ ≤ b := by
  have h := tuple_degree_le_orbit (ι := Unit) (fun _ => x) (fun _ => hx)
  rw [show (fun σ : L ≃ₐ[K] L => fun _ : Unit => σ x) = Function.const Unit ∘ (fun σ => σ x)
    from rfl, Set.range_comp, Function.const_injective.encard_image, Set.range_const] at h
  exact_mod_cast h.trans hb

end OrdinaryML
