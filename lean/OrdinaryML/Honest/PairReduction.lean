-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.LocalGeometry

/-!
# Integral and formal points on a product

Reduction is computed factor by factor. In particular an identification
with the two individual formal groups gives an embedding into the generic
fibre with exactly the kernel of reduction as its image.
-/

@[expose] public section
namespace OrdinaryML.Honest
open SemiabelianVariety

/-- Integral points over the perfect valuation ring, residue points, and
reduction. The points over the valuation ring of the algebraic closure
are division-closed by Ziegler, Lemma 4.18. -/
structure IntegralModel (M : Type) [AddCommGroup M] where
  integral : AddSubgroup M
  valuation : AddSubgroup M
  perfect : AddSubgroup M
  residue : Type
  [group : AddCommGroup residue]
  [finite : Finite residue]
  red : integral →+ residue
  incl : integral ≤ valuation
  intersection : perfect ⊓ valuation ≤ integral
  ziegler : ∀ x : M, ∀ n : ℤ, n ≠ 0 → n • x ∈ valuation → x ∈ valuation

attribute [instance] IntegralModel.group IntegralModel.finite

namespace IntegralModel
variable {M : Type} [AddCommGroup M]

def formal (I : IntegralModel M) : AddSubgroup M := I.red.ker.map I.integral.subtype

theorem formal_iff (I : IntegralModel M) (x : I.integral) :
    (x : M) ∈ I.formal ↔ I.red x = 0 := by
  constructor
  · rintro ⟨y, hy, h⟩
    have e : y = x := Subtype.ext h
    exact e ▸ (show I.red y = 0 from hy)
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem integral_of_multiple (I : IntegralModel M) {x : M} (hx : x ∈ I.perfect)
    {n : ℤ} (hn : n ≠ 0) (h : n • x ∈ I.integral) : x ∈ I.integral :=
  I.intersection ⟨hx, I.ziegler x n hn (I.incl h)⟩

end IntegralModel

namespace PairReduction

variable {L : Type} [Field L]
    (B : LocalProducts L) {A C : SemiabelianVariety L}
    (I : IntegralModel A.RationalPoints) (J : IntegralModel C.RationalPoints)

noncomputable def integral : AddSubgroup (RationalPoints (B.prod A C)) :=
  I.integral.comap (mapPoints B.fst) ⊓ J.integral.comap (mapPoints B.snd)

noncomputable def red : integral B I J →+ I.residue × J.residue :=
  let f : integral B I J →+ I.integral :=
    ((mapPoints B.fst).comp (integral B I J).subtype).codRestrict I.integral (fun x => x.2.1)
  let g : integral B I J →+ J.integral :=
    ((mapPoints B.snd).comp (integral B I J).subtype).codRestrict J.integral (fun x => x.2.2)
  (I.red.comp f).prod (J.red.comp g)

noncomputable def embed : I.formal × J.formal →+ RationalPoints (B.prod A C) where
  toFun z := mapPoints B.inl z.1 + mapPoints B.inr z.2
  map_zero' := by simp
  map_add' := by intro z w; simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, map_add]; abel

theorem fst_embed (z : I.formal × J.formal) :
    mapPoints B.fst (embed B I J z) = z.1.val := by
  simp only [embed, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, B.hom_fst_inl, B.hom_fst_inr,
    add_zero]

theorem snd_embed (z : I.formal × J.formal) :
    mapPoints B.snd (embed B I J z) = z.2.val := by
  simp only [embed, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, B.hom_snd_inl, B.hom_snd_inr,
    zero_add]

theorem injective : Function.Injective (embed B I J) := by
  intro x y h
  apply Prod.ext
  · exact Subtype.ext (by rw [← fst_embed B I J x, ← fst_embed B I J y, h])
  · exact Subtype.ext (by rw [← snd_embed B I J x, ← snd_embed B I J y, h])

theorem red_zero (x : integral B I J) :
    red B I J x = 0 ↔ x.val ∈ Set.range (embed B I J) := by
  let a : I.integral := ⟨mapPoints B.fst x.val, x.2.1⟩
  let c : J.integral := ⟨mapPoints B.snd x.val, x.2.2⟩
  change (I.red a, J.red c) = (0, 0) ↔ _
  rw [Prod.mk.injEq, ← I.formal_iff, ← J.formal_iff]
  constructor
  · rintro ⟨ha, hc⟩
    exact ⟨(⟨_, ha⟩, ⟨_, hc⟩), B.hom_inl_add_inr x.val⟩
  · rintro ⟨z, hz⟩
    change mapPoints B.fst x.val ∈ I.formal ∧ mapPoints B.snd x.val ∈ J.formal
    rw [← hz, fst_embed, snd_embed]
    exact ⟨z.1.2, z.2.2⟩

theorem kernel {D : Type} [AddCommGroup D] (e : D ≃+ I.formal × J.formal)
    (x : integral B I J) :
    red B I J x = 0 ↔ x.val ∈ Set.range ((embed B I J).comp e.toAddMonoidHom) := by
  rw [red_zero]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨e.symm z, ?_⟩
    change embed B I J (e (e.symm z)) = _
    rwa [e.apply_symm_apply]
  · rintro ⟨z, hz⟩
    exact ⟨e z, hz⟩

theorem division {x : RationalPoints (B.prod A C)} (ha : mapPoints B.fst x ∈ I.perfect)
    (hc : mapPoints B.snd x ∈ J.perfect) {n : ℤ} (hn : n ≠ 0)
    (h : n • x ∈ integral B I J) : x ∈ integral B I J := by
  refine ⟨I.integral_of_multiple ha hn ?_, J.integral_of_multiple hc hn ?_⟩
  · rw [← map_zsmul]; exact h.1
  · rw [← map_zsmul]; exact h.2

end PairReduction
end OrdinaryML.Honest
