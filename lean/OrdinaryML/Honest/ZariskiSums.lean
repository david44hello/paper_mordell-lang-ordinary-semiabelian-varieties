-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts

/-! # Sums and open maps for the Zariski topology on points -/

@[expose] public section
open Set
namespace OrdinaryML.Honest
open SemiabelianVariety

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [TopologicalSpace M] [TopologicalSpace N]

private theorem closure_add (hc : ∀ a : M, Continuous (a + ·))
    (X Y S T : Set M) (_ : S ⊆ X) (_ : T ⊆ Y) (hs : X ⊆ closure S) (ht : Y ⊆ closure T) :
    image2 (· + ·) X Y ⊆ closure (image2 (· + ·) S T) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hr (b : M) : Continuous (· + b) := by simpa only [add_comm b] using hc b
  have h : (· + y) '' S ⊆ closure (image2 (· + ·) S T) := by
    rintro _ ⟨s, hs', rfl⟩
    exact map_mem_closure (hc s) (ht hy) (fun t h => ⟨s, hs', t, h, rfl⟩)
  exact closure_minimal h isClosed_closure
    (image_closure_subset_closure_image (hr y) ⟨x, hs hx, rfl⟩)

private theorem irreducible_add (hc : ∀ a : M, Continuous (a + ·))
    (X Y : Set M) (hx : IsIrreducible X) (hy : IsIrreducible Y) :
    IsIrreducible (image2 (· + ·) X Y) := by
  have hr (b : M) : Continuous (· + b) := by simpa only [add_comm b] using hc b
  refine ⟨hx.1.image2 hy.1, ?_⟩
  rintro U V hu hv ⟨_, ⟨x, hx', y, hy', rfl⟩, hxy⟩ ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩
  obtain ⟨c, hcx, hcy, hcb⟩ := hx.2 _ _ (hu.preimage (hr y)) (hv.preimage (hr b))
    ⟨x, hx', hxy⟩ ⟨a, ha, hab⟩
  obtain ⟨d, hdy, hcu, hcv⟩ := hy.2 _ _ (hu.preimage (hc c)) (hv.preimage (hc c))
    ⟨y, hy', hcy⟩ ⟨b, hb, hcb⟩
  exact ⟨_, ⟨c, hcx, d, hdy, rfl⟩, hcu, hcv⟩

private theorem open_of_quotient (hc : ∀ a : M, Continuous (a + ·))
    (f : M →+ N) (h : Topology.IsQuotientMap f) : IsOpenMap f := by
  intro U hu
  apply h.isOpen_preimage.mp
  have e : f ⁻¹' (f '' U) = ⋃ k : f.ker, (k.val + ·) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      have hk : y - x ∈ f.ker := AddMonoidHom.mem_ker.mpr (by rw [map_sub, he, sub_self])
      exact mem_iUnion.mpr ⟨⟨_, hk⟩, by simpa using hy⟩
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact ⟨k.val + x, hk, by rw [map_add, AddMonoidHom.mem_ker.mp k.property, zero_add]⟩
  rw [e]
  exact isOpen_iUnion fun k => hu.preimage (hc _)

namespace GroupFacts
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L]

omit [IsAlgClosed L] in
theorem sums (G : SemiabelianVariety L) : ∀ (X Y S T : Set G.RationalPoints),
    S ⊆ X → T ⊆ Y → X ⊆ closure S → Y ⊆ closure T →
    image2 (· + ·) X Y ⊆ closure (image2 (· + ·) S T) :=
  closure_add (SemiabelianVariety.continuous_add_left G)

omit [IsAlgClosed L] in
theorem irreducible_sums (G : SemiabelianVariety L) : ∀ X Y : Set G.RationalPoints,
    IsIrreducible X → IsIrreducible Y → IsIrreducible (image2 (· + ·) X Y) :=
  irreducible_add (SemiabelianVariety.continuous_add_left G)

theorem isOpenMap_of_surjective (B : GroupFacts p L) {G H : SemiabelianVariety L}
    (f : Hom G H) (hs : Function.Surjective (mapPoints f)) : IsOpenMap (mapPoints f) :=
  open_of_quotient (SemiabelianVariety.continuous_add_left G) (mapPoints f) (B.quotientMap f hs)

end GroupFacts
end OrdinaryML.Honest
