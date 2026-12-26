-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import OrdinaryML.Honest.TorsionDensity
public import OrdinaryML.Proofs.Stage2

/-!
# Images and inverse images in the proof of Lemma 5.1

The point topology on a product need not be the product of the Zariski
topologies. This argument uses only continuity of translations and the
openness of a surjective homomorphism.
-/
@[expose] public section
namespace OrdinaryML.Honest
open Set SemiabelianVariety

private theorem proper_image {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [TopologicalSpace M] (hc : ∀ x : M, Continuous (x + ·))
    (f : M →+ N) (hf : (f.ker : Set M).Finite) (X Z : Set M)
    (hi : IsIrreducible X) (hz : IsClosed Z) (hs : Z ⊆ X) (hne : Z ≠ X) :
    f '' Z ≠ f '' X := by
  intro e
  let T := fun a : M => (a + ·) ⁻¹' Z
  have hcov : X ⊆ ⋃ a ∈ (f.ker : Set M), T a := by
    intro x hx
    have hx' : f x ∈ f '' Z := e.symm ▸ mem_image_of_mem f hx
    obtain ⟨z, hz', eq⟩ := hx'
    refine mem_iUnion₂.mpr ⟨z - x, ?_, ?_⟩
    · exact AddMonoidHom.mem_ker.mpr (by rw [map_sub, eq, sub_self])
    · change z - x + x ∈ Z
      rwa [sub_add_cancel]
  obtain ⟨a, ha, h⟩ := OrdinaryML.dense_piece hi T hf (hcov.trans subset_closure)
  rw [(hz.preimage (hc a)).closure_eq] at h
  have hadd : ∀ x ∈ X, a + x ∈ Z := fun _ hx => h hx
  obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (torsion_of_finite hf ha)
  apply hne
  refine Subset.antisymm hs ?_
  intro x hx
  have iter (m : ℕ) : m • a + x ∈ X := by
    induction m with
    | zero => simpa
    | succ m ih => rw [succ_nsmul', add_assoc]; exact hs (hadd _ ih)
  cases n with
  | zero => omega
  | succ n =>
    have hlast := hadd _ (iter n)
    rw [← add_assoc, ← succ_nsmul', he, zero_add] at hlast
    exact hlast

namespace GroupFacts
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] (B : GroupFacts p L)

omit [IsAlgClosed L] in
theorem properImage {G H : SemiabelianVariety L} (f : Hom G H)
    (hf : (mapPoints f).ker.carrier.Finite) (X Z : Set G.RationalPoints) (_ : IsClosed X)
    (hi : IsIrreducible X) (hz : IsClosed Z) (hs : Z ⊆ X) (hne : Z ≠ X) :
    mapPoints f '' Z ≠ mapPoints f '' X :=
  proper_image (SemiabelianVariety.continuous_add_left G) (mapPoints f) hf X Z hi hz hs hne

include B in
theorem preimage {G Q U : SemiabelianVariety L} (ρ : Hom G Q) (i : Hom U Q)
    (hs : Function.Surjective (mapPoints ρ))
    (hi : IsIrreducible ((mapPoints ρ).ker : Set G.RationalPoints)) :
    IsIrreducible (mapPoints ρ ⁻¹' range (mapPoints i)) := by
  have : IrreducibleSpace U.RationalPoints := B.irreducibleSpace U
  have hr : IsIrreducible (range (mapPoints i)) := by
    rw [← image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (continuous_mapPoints i).continuousOn
  refine hr.preimage_of_isPreirreducible_fiber _ (B.isOpenMap_of_surjective ρ hs) ?_
    ⟨_, ⟨0, rfl⟩, hs _⟩
  intro y
  obtain ⟨x, rfl⟩ := hs y
  have e : mapPoints ρ ⁻¹' {mapPoints ρ x} =
      (x + ·) '' ((mapPoints ρ).ker : Set G.RationalPoints) := by
    ext z
    change mapPoints ρ z = mapPoints ρ x ↔ _
    constructor
    · intro hz
      exact ⟨z - x, AddMonoidHom.mem_ker.mpr (by rw [map_sub, hz, sub_self]), by abel_nf⟩
    · rintro ⟨w, hw, rfl⟩
      rw [map_add, AddMonoidHom.mem_ker.mp hw, add_zero]
  rw [e]
  exact (hi.image _ (SemiabelianVariety.continuous_add_left G x).continuousOn).2

end GroupFacts
end OrdinaryML.Honest
