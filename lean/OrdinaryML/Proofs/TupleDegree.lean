-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import OrdinaryML.Proofs.AlgebraicTuple

open IntermediateField

namespace OrdinaryML

/-- The degree bound for a point with finitely many coordinates, algebraic over the perfect `K`,
in any algebraically closed `L` (which may be transcendental over `K`): `tuple_degree_le_orbit`. -/
public theorem sec7_1_tuple_degree_proof {K L ι : Type*} [Field K] [PerfectField K] [Field L]
    [IsAlgClosed L] [Algebra K L] [Finite ι] (x : ι → L) (hx : ∀ i, IsAlgebraic K (x i)) (b : ℕ)
    (hb : (Set.range fun σ : L ≃ₐ[K] L => fun i => σ (x i)).encard ≤ b) :
    Module.finrank K (IntermediateField.adjoin K (Set.range x)) ≤ b := by
  have h := (tuple_degree_le_orbit x hx).trans hb
  exact_mod_cast h

end OrdinaryML
