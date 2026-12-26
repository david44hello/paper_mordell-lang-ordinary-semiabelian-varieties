-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.ZariskiSums


/-!
# Density of torsion in closed subgroups

Work modulo the closure of all torsion. A torsion point of this quotient
lifts to a torsion point, by divisibility on the identity component.
The prime-to-characteristic torsion formula in the quotient forces its
torus rank and abelian dimension to vanish.
-/

@[expose] public section
open Set
namespace OrdinaryML.Honest
open SemiabelianVariety

variable {L : Type} [Field L] [IsAlgClosed L] {p : ℕ} [Fact p.Prime]

/-- Geometric torsion count for multiplication by p+1, and the dimension
formula for the extension by the torus. Only one prime-to-p level is needed. -/
structure TorsionInputs (p : ℕ) (L : Type) [Field L] : Prop where
  count : ∀ G : SemiabelianVariety L, ∃ t : ℕ,
    {x : G.RationalPoints | (p + 1) • x = 0}.ncard = (p + 1) ^ (t + 2 * G.abDim) ∧
    (t = 0 → G.abDim = 0 → Subsingleton G.RationalPoints)

theorem torsion_of_finite {M : Type} [AddCommGroup M] {H : AddSubgroup M}
    (h : (H : Set M).Finite) {x : M} (hx : x ∈ H) : IsOfFinAddOrder x := by
  have : Finite H := h.to_subtype
  exact H.subtype.isOfFinAddOrder (isOfFinAddOrder_of_finite (⟨x, hx⟩ : H))

namespace GroupFacts

variable (B : GroupFacts p L) {G : SemiabelianVariety L}

include B in
/-- If a positive multiple of a point lies in a closed subgroup, a point of
its identity component can be subtracted to leave a torsion point. -/
theorem adjust (S : AddSubgroup G.RationalPoints) (hc : IsClosed (S : Set G.RationalPoints))
    (x : G.RationalPoints) (n : ℕ) (hn : 0 < n) (hx : n • x ∈ S) :
    ∃ (H : SemiabelianVariety L) (i : Hom H G), Set.range (mapPoints i) ⊆ S ∧
      ∃ y, IsOfFinAddOrder (x - mapPoints i y) := by
  obtain ⟨H, i, c, _, hS, hcov⟩ := B.exists_identityComponent G S hc
  let q := QuotientAddGroup.mk' (mapPoints i).range
  have hfin : ((S.map q) : Set (G.RationalPoints ⧸ (mapPoints i).range)).Finite := by
    refine (c.finite_toSet.image q).subset ?_
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨a, ha, r, ⟨y, rfl⟩, rfl⟩ := mem_iUnion₂.mp (hcov hk)
    exact ⟨a, ha, (QuotientAddGroup.mk'_eq_mk' _).2 ⟨_, ⟨y, rfl⟩, rfl⟩⟩
  obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (torsion_of_finite hfin (AddSubgroup.mem_map_of_mem q hx))
  unfold q at hmx
  rw [← map_nsmul, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk'] at hmx
  obtain ⟨r, hr⟩ := AddMonoidHom.mem_range.mp hmx
  obtain ⟨y, hy⟩ := B.divisible H r (n*m) (Nat.mul_pos hn hm).ne'
  refine ⟨H, i, hS, y, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n*m, Nat.mul_pos hn hm, ?_⟩⟩
  rw [smul_sub, ← map_nsmul, hy, hr, mul_nsmul, sub_self]

private def closureSubgroup {M : Type} [AddCommGroup M] [TopologicalSpace M]
    (hn : Continuous (fun x : M => -x))
    (ha : ∀ (X Y S T : Set M), S ⊆ X → T ⊆ Y → X ⊆ closure S → Y ⊆ closure T →
      Set.image2 (· + ·) X Y ⊆ closure (Set.image2 (· + ·) S T)) : AddSubgroup M where
  carrier := closure {x | IsOfFinAddOrder x}
  zero_mem' := by
    apply subset_closure
    show IsOfFinAddOrder (0 : M)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, one_smul ℕ _⟩
  add_mem' := by
    intro x y hx hy
    let S := {a : M | IsOfFinAddOrder a}
    have h : x + y ∈ Set.image2 (· + ·) (closure S) (closure S) := ⟨x, hx, y, hy, rfl⟩
    have he := ha (closure S) (closure S) S S subset_closure subset_closure
      (Set.Subset.refl _) (Set.Subset.refl _) h
    refine (closure_mono (s := Set.image2 (· + ·) S S) (t := S) ?_) he
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact IsOfFinAddOrder.add hu hv
  neg_mem' := by
    intro x hx
    let S := {a : M | IsOfFinAddOrder a}
    exact map_mem_closure (s := S) (t := S) hn hx (fun _ ht => IsOfFinAddOrder.neg ht)

include B in
theorem dense (D : TorsionInputs p L) (G : SemiabelianVariety L) (x : G.RationalPoints) :
    x ∈ closure {y : G.RationalPoints | IsOfFinAddOrder y} := by
  let S := closureSubgroup (SemiabelianVariety.continuous_neg G) (GroupFacts.sums G)
  obtain ⟨Q, q, hq, eq, _⟩ := B.exists_quotient G S isClosed_closure
  have htriv : {y : Q.RationalPoints | (p+1) • y = 0} = {0} := by
    ext y
    change (p + 1) • y = 0 ↔ y = 0
    refine ⟨?_, fun h => by rw [h, smul_zero]⟩
    intro hy
    obtain ⟨z, rfl⟩ := hq y
    rw [← map_nsmul, ← AddMonoidHom.mem_ker, eq] at hy
    obtain ⟨H, i, hS, w, hw⟩ := B.adjust S isClosed_closure z _ (Nat.succ_pos p) hy
    have hzw : z - mapPoints i w ∈ S :=
      subset_closure (s := {a : G.RationalPoints | IsOfFinAddOrder a}) hw
    rw [← AddMonoidHom.mem_ker, eq]
    exact (sub_add_cancel z (mapPoints i w)) ▸ S.add_mem hzw (hS ⟨w, rfl⟩)
  obtain ⟨t, hcount, hd⟩ := D.count Q
  rw [htriv, Set.ncard_singleton] at hcount
  have hp := (Fact.out : p.Prime).pos
  have hz : t + 2 * Q.abDim = 0 := by
    by_contra hn
    have hlt : 1 < (p + 1) ^ (t + 2 * Q.abDim) := one_lt_pow₀ (by omega) hn
    exact hlt.ne hcount
  have := hd (by omega) (by omega)
  have hx : x ∈ (mapPoints q).ker := AddMonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  rw [eq] at hx
  exact hx

private theorem density_translation {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [TopologicalSpace M] [TopologicalSpace N]
    (f : M →+ N) (S : AddSubgroup N) (hx : ∀ y, f y ∈ S)
    (y : M) (hd : y ∈ closure {a | IsOfFinAddOrder a})
    (x : N) (hs : x ∈ S) (ht : IsOfFinAddOrder (x - f y))
    (hc : Continuous (fun z => x - f y + f z)) :
    x ∈ closure ((S : Set N) ∩ {a | IsOfFinAddOrder a}) := by
  have h := map_mem_closure hc hd (t := (S : Set N) ∩ {z | IsOfFinAddOrder z})
    (fun z hz => ⟨S.add_mem (S.sub_mem hs (hx y)) (hx z), ht.add (f.isOfFinAddOrder hz)⟩)
  simpa using h

include B in
theorem dense_subgroup (D : TorsionInputs p L) (G : SemiabelianVariety L)
    (S : AddSubgroup G.RationalPoints) (hc : IsClosed (S : Set G.RationalPoints)) :
    (S : Set G.RationalPoints) ⊆ closure ((S : Set G.RationalPoints) ∩ {x | IsOfFinAddOrder x}) := by
  intro x hx
  obtain ⟨H, i, hS, y, hy⟩ := B.adjust S hc x 1 Nat.one_pos (by rwa [one_smul])
  exact density_translation (mapPoints i) S (fun z => hS ⟨z, rfl⟩) y (B.dense D H y) x hx hy
    ((SemiabelianVariety.continuous_add_left G (x - mapPoints i y)).comp (continuous_mapPoints i))

end GroupFacts
end OrdinaryML.Honest
