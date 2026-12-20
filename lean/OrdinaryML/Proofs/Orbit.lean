-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Topology.Compactness.Compact

/-! # Bilateral translates by two nested inductions

Use a finite cover of the whole integral set. For a centre y the remainder
lies in the intersection of X with all its translates by the negative orbit
of y. If this intersection is proper we use Noetherian induction. If it is
all of X, we keep the same centres and use induction on the depth instead.
This avoids choosing a representative of least depth modulo the stabilizer.
-/

open Set Topology

namespace OrdinaryML

section

variable {V : Type*} [AddCommGroup V] (F : ℤ →+ AddAut V)

private def cut (X : Set V) (y : V) : Set V :=
  {u | u ∈ X ∧ ∀ j : ℤ, u + F j y ∈ X}

private def centred (X : Set V) (a x : V) : Prop :=
  ∀ j : ℤ, a + F j (x - a) ∈ X

private theorem orbit_lift {X : Set V} {a y u : V}
    (h : centred F (cut F X y) a u) (l : ℤ) :
    centred F X a (u + F l y) := by
  intro j
  rw [add_sub_right_comm, map_add, ← add_assoc]
  have h' := (h j).2 (j + l)
  rwa [map_add, AddAut.add_apply] at h'

private theorem invariance (X : Set V) (a : V) :
    let T := {v | ∀ j : ℤ, a + F j v ∈ X}
    F 1 '' T = T := by
  intro T
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩ j
    have := hv (j + 1)
    rwa [map_add, AddAut.add_apply] at this
  · intro v hv
    refine ⟨F (-1) v, ?_, ?_⟩
    · intro j
      have := hv (j + -1)
      rwa [map_add, AddAut.add_apply] at this
    · rw [map_neg, AddAut.apply_neg_self]

private theorem decompose {X : Set V} {A : Set V} (hA : A.Finite)
    (hc : ∀ x ∈ X, ∃ a ∈ A, centred F X a x) :
    ∃ B : Set V, B.Finite ∧ ∃ T : V → Set V, (∀ a ∈ B, F 1 '' T a = T a) ∧
      X = ⋃ a ∈ B, (a + ·) '' T a := by
  refine ⟨A, hA, fun a => {v | ∀ j : ℤ, a + F j v ∈ X}, fun a _ => invariance F X a, ?_⟩
  ext x
  rw [mem_iUnion₂]
  constructor
  · intro hx
    obtain ⟨a, ha, h⟩ := hc x hx
    exact ⟨a, ha, x - a, h, add_sub_cancel _ _⟩
  · rintro ⟨a, _, v, h, rfl⟩
    simpa only [map_zero, AddAut.zero_apply] using h 0

variable {M : Set V}

private theorem forward (hm : MapsTo (F 1) M M) (n : ℕ) {x : V} (hx : x ∈ M) :
    F n x ∈ M := by
  induction n with
  | zero => simpa only [Int.natCast_zero, map_zero, AddAut.zero_apply]
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ) = 1 + n by omega, map_add, AddAut.add_apply]
    exact hm ih

private theorem reduce_depth (hm : MapsTo (F 1) M M) {n c : ℕ} (hc : 0 < c)
    {x y : V} (hz : F (n + 1 : ℕ) x - y ∈ F c '' M) :
    F n (x - F (-(↑(n + 1 : ℕ) : ℤ)) y) ∈ M := by
  obtain ⟨z, hzm, he⟩ := hz
  have h : F n (x - F (-(↑(n + 1 : ℕ) : ℤ)) y) = F ((c - 1 : ℕ) : ℤ) z := by
    apply (F 1).injective
    rw [← AddAut.add_apply, ← map_add, ← AddAut.add_apply V (F 1), ← map_add,
      show (1 : ℤ) + n = ↑(n + 1 : ℕ) by omega,
      show (1 : ℤ) + ↑(c - 1 : ℕ) = ↑c by omega, map_sub, map_neg, AddAut.apply_neg_self, he]
  rw [h]
  exact forward F hm _ hzm

variable [TopologicalSpace V]

private theorem bounded {X : Set V} (N : ℕ)
    (hK : IsCompact {x | x ∈ X ∧ F N x ∈ M})
    (hl : ∀ a ∈ X, F N a ∈ M → {x | ∀ j : ℤ, a + F j (x - a) ∈ X} ∈
      𝓝[{x | x ∈ X ∧ F N x ∈ M}] a) :
    ∃ A : Set V, A.Finite ∧ ∀ x ∈ X, F N x ∈ M → ∃ a ∈ A, centred F X a x := by
  obtain ⟨t, _, ht⟩ := hK.elim_nhdsWithin_subcover
    (fun a => {x | centred F X a x}) (fun a ha => hl a ha.1 ha.2)
  refine ⟨t, t.finite_toSet, ?_⟩
  intro x hx hm
  obtain ⟨a, ha, hc⟩ := mem_iUnion₂.mp (ht ⟨hx, hm⟩)
  exact ⟨a, ha, hc⟩

private theorem uniform_cut {X : Set V} (hf : MapsTo (F 1) M M)
    (hK : IsCompact M) (ho : ∀ y ∈ M, ∀ c : ℕ, {w | w - y ∈ F c '' M} ∈ 𝓝[M] y)
    (hd : ∀ y ∈ M, ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, c ≤ n → ∀ x ∈ X,
      F n x - y ∈ F c '' M → x - F (-(n : ℤ)) y ∈ cut F X y) :
    ∃ N : ℕ, ∃ Y : Set V, Y.Finite ∧ ∀ n : ℕ, N ≤ n → ∀ x ∈ X, F (n + 1 : ℕ) x ∈ M →
      ∃ y ∈ Y, ∃ u ∈ cut F X y, x = u + F (-(↑(n + 1 : ℕ) : ℤ)) y ∧
        F n u ∈ M := by
  choose c hc he using hd
  obtain ⟨t, ht⟩ := hK.elim_nhdsWithin_subcover'
    (fun y hy => {w | w - y ∈ F (c y hy) '' M}) (fun y hy => ho y hy _)
  obtain ⟨N, hN⟩ := (t.finite_toSet.image (fun y : M => c y y.2)).bddAbove
  refine ⟨N, Subtype.val '' (t : Set M), t.finite_toSet.image _, ?_⟩
  intro n hn x hx hm
  obtain ⟨y, hy, hz⟩ := mem_iUnion₂.mp (ht hm)
  have hle : c y y.2 ≤ N := hN ⟨y, hy, rfl⟩
  exact ⟨y, ⟨y, hy, rfl⟩, _, he y y.2 (n+1) (by omega) x hx hz,
    (sub_add_cancel _ _).symm, reduce_depth F hf (hc y y.2) hz⟩

omit [TopologicalSpace V] in
private theorem centres_step {X : Set V} (hf : MapsTo (F 1) M M)
    (hsmall : ∀ y, cut F X y ≠ X → ∃ A : Set V, A.Finite ∧
      ∀ x ∈ cut F X y, ∃ a ∈ A, centred F (cut F X y) a x)
    (N : ℕ) (Y : Set V) (hY : Y.Finite)
    (hdeep : ∀ n : ℕ, N ≤ n → ∀ x ∈ X, F (n + 1 : ℕ) x ∈ M →
      ∃ y ∈ Y, ∃ u ∈ cut F X y, x = u + F (-(↑(n + 1 : ℕ) : ℤ)) y ∧ F n u ∈ M)
    (hbase : ∃ A : Set V, A.Finite ∧ ∀ x ∈ X, F N x ∈ M → ∃ a ∈ A, centred F X a x)
    (hexh : ∀ x : V, ∃ n : ℕ, F n x ∈ M) :
    ∃ A : Set V, A.Finite ∧ ∀ x ∈ X, ∃ a ∈ A, centred F X a x := by
  classical
  obtain ⟨B, hB, hb⟩ := hbase
  have hc (y : V) : ∃ A : Set V, A.Finite ∧ (cut F X y ≠ X →
      ∀ x ∈ cut F X y, ∃ a ∈ A, centred F (cut F X y) a x) := by
    by_cases h : cut F X y = X
    · exact ⟨∅, finite_empty, fun hne => (hne h).elim⟩
    obtain ⟨A, ha, h'⟩ := hsmall y h
    exact ⟨A, ha, fun _ => h'⟩
  choose A ha hcov using hc
  let C := B ∪ ⋃ y ∈ Y, A y
  refine ⟨C, hB.union (hY.biUnion (fun y _ => ha y)), ?_⟩
  have hlow (n : ℕ) (hn : n ≤ N) (x : V) (hx : x ∈ X) (hm : F n x ∈ M) :
      ∃ a ∈ C, centred F X a x := by
    have h := forward F hf (N - n) hm
    rw [← AddAut.add_apply, ← map_add, show (↑(N - n : ℕ) : ℤ) + n = N by omega] at h
    obtain ⟨a, hab, ha'⟩ := hb x hx h
    exact ⟨a, Or.inl hab, ha'⟩
  intro x hx
  obtain ⟨n, hn⟩ := hexh x
  induction n generalizing x with
  | zero => exact hlow 0 (Nat.zero_le _) x hx hn
  | succ n ih =>
    by_cases h : N ≤ n
    · obtain ⟨y, hy, u, hu, hxu, hm⟩ := hdeep n h x hx hn
      have hu' : ∃ a ∈ C, centred F (cut F X y) a u := by
        by_cases he : cut F X y = X
        · rw [he]
          exact ih u hu.1 hm
        obtain ⟨a, hay, ha'⟩ := hcov y he u hu
        exact ⟨a, Or.inr (mem_iUnion₂.mpr ⟨y, hy, hay⟩), ha'⟩
      obtain ⟨a, hac, ha'⟩ := hu'
      rw [hxu]
      exact ⟨a, hac, orbit_lift F ha' _⟩
    · exact hlow (n + 1) (by omega) x hx hn

/-- Local to global bilateral decomposition on the union of inverse Frobenius
images of an integral set M. The family of closed traces is Noetherian and
closed under intersecting with translates along an orbit. The two local
hypotheses concern neighbourhoods at bounded depth and the separation of
one variable at high depth, respectively. -/
public theorem theorem_B_reduction_proof {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    (F : ℤ →+ AddAut V) {M : Set V} {P : Set (Set V)}
    (wf : P.WellFoundedOn (· ⊂ ·))
    (hcut : ∀ X ∈ P, ∀ y, {u | u ∈ X ∧ ∀ j : ℤ, u + F j y ∈ X} ∈ P)
    (hf : Set.MapsTo (F 1) M M) (hexh : ∀ x : V, ∃ n : ℕ, F (n : ℤ) x ∈ M)
    (hK : IsCompact M) (ho : ∀ y ∈ M, ∀ c : ℕ, {w | w - y ∈ F (c : ℤ) '' M} ∈ 𝓝[M] y)
    (hlev : ∀ X ∈ P, ∀ N : ℕ, IsCompact {x | x ∈ X ∧ F (N : ℤ) x ∈ M})
    (hl : ∀ X ∈ P, ∀ N : ℕ, ∀ a ∈ X, F (N : ℤ) a ∈ M →
      {x | ∀ j : ℤ, a + F j (x - a) ∈ X} ∈ 𝓝[{x | x ∈ X ∧ F (N : ℤ) x ∈ M}] a)
    (hd : ∀ X ∈ P, ∀ y ∈ M, ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, c ≤ n → ∀ x ∈ X,
      F (n : ℤ) x - y ∈ F (c : ℤ) '' M → x - F (-(n : ℤ)) y ∈ X ∧
        ∀ j : ℤ, x - F (-(n : ℤ)) y + F j y ∈ X)
    (X : Set V) (hX : X ∈ P) :
    ∃ A : Set V, A.Finite ∧ ∃ T : V → Set V, (∀ a ∈ A, F 1 '' T a = T a) ∧
      X = ⋃ a ∈ A, (a + ·) '' T a := by
  suffices ∃ A : Set V, A.Finite ∧ ∀ x ∈ X, ∃ a ∈ A, centred F X a x by
    obtain ⟨A, ha, hc⟩ := this
    exact decompose F ha hc
  refine wf.induction hX (P := fun D =>
    ∃ A : Set V, A.Finite ∧ ∀ x ∈ D, ∃ a ∈ A, centred F D a x) ?_
  intro X hX ih
  obtain ⟨N, Y, hY, hu⟩ := uniform_cut F hf hK ho (hd X hX)
  apply centres_step F hf _ N Y hY hu (bounded F N (hlev X hX N) (hl X hX N)) hexh
  intro y hne
  exact ih (cut F X y) (hcut X hX y)
    (ssubset_iff_subset_ne.mpr ⟨fun _ h => h.1, hne⟩)

end

end OrdinaryML
