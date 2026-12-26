-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.GroupFacts
public import OrdinaryML.Proofs.Small

/-!
# Invariance of p-rank by counting higher torsion

A divisible group with p^r elements killed by p has p^(mr) elements
killed by p^m. An isogeny bounds the possible loss by a constant,
independent of m. The same comparison in reverse gives equality.
-/
@[expose] public section

namespace OrdinaryML.Honest
namespace TorsionCount
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

abbrev Killed (M : Type) [AddCommGroup M] (n : ℕ) := {x : M // n • x = 0}

private theorem product (a b : ℕ) (h : ∀ x : M, ∃ y, a • y = x) :
    Nat.card (Killed M (a*b)) = Nat.card (Killed M a) * Nat.card (Killed M b) := by
  choose lift hl using h
  let split (z : Killed M (a*b)) : Killed M a × Killed M b :=
    (⟨z.val - lift (a • z.val), by rw [smul_sub, hl, sub_self]⟩,
     ⟨a • z.val, by rw [← mul_smul, Nat.mul_comm]; exact z.property⟩)
  let join (x : Killed M a × Killed M b) : Killed M (a*b) :=
    ⟨x.1.val + lift x.2.val, by
      rw [Nat.mul_comm, mul_smul, smul_add, x.1.property, zero_add, hl, x.2.property]⟩
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine ⟨split, join, ?_, ?_⟩
  · intro z
    exact Subtype.ext (sub_add_cancel _ _)
  · rintro ⟨x, y⟩
    apply Prod.ext <;> apply Subtype.ext <;> dsimp only [split, join] <;>
      rw [smul_add, x.property, zero_add, hl]
    exact add_sub_cancel_right _ _

theorem powers {p r : ℕ} (h : ∀ x : M, ∃ y, p • y = x)
    (hcard : Nat.card (Killed M p) = p ^ r) (m : ℕ) :
    Nat.card (Killed M (p ^ m)) = p ^ (m * r) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_mul, pow_zero]
    have he : Killed M 1 ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨0, one_smul ℕ _⟩,
        fun x => Subtype.ext (by simpa using x.property.symm), fun _ => rfl⟩
    rw [Nat.card_congr he]; simp
  | succ m ih =>
    rw [pow_succ', product p _ h, hcard, ih, ← pow_add, Nat.succ_mul, Nat.add_comm]

private theorem bound (f : M →+ N) (hs : Function.Surjective f) (hf : Finite f.ker)
    (n : ℕ) (ht : Finite (Killed N n)) :
    Nat.card (Killed M n) ≤ Nat.card f.ker * Nat.card (Killed N n) := by
  choose sec hsec using hs
  let g (x : Killed M n) : f.ker × Killed N n :=
    (⟨x.val - sec (f x.val), AddMonoidHom.mem_ker.mpr (by rw [map_sub, hsec, sub_self])⟩,
     ⟨f x.val, by rw [← map_nsmul, x.property, map_zero]⟩)
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective g
  intro x y h
  have e : f x.val = f y.val := congrArg (fun z => z.2.val) h
  have hxy : x.val - sec (f x.val) = y.val - sec (f y.val) := congrArg (fun z => z.1.val) h
  rw [e] at hxy
  exact Subtype.ext (by simpa using congrArg (· + sec (f y.val)) hxy)

theorem le {p r s : ℕ} (hp : p.Prime)
    (dM : ∀ x : M, ∃ y, p • y = x) (dN : ∀ y : N, ∃ z, p • z = y)
    (hM : Nat.card (Killed M p) = p ^ r) (hN : Nat.card (Killed N p) = p ^ s)
    (f : M →+ N) (hs : Function.Surjective f) (hf : f.ker.carrier.Finite) : r ≤ s := by
  rcases le_total r s with h | h
  · exact h
  have hbound (m : ℕ) : p ^ (m * r) ≤ Nat.card f.ker * p ^ (m * s) := by
    rw [← powers dM hM m, ← powers dN hN m]
    exact bound f hs hf.to_subtype _ (Nat.finite_of_card_ne_zero
      (by rw [powers dN hN]; exact pow_ne_zero _ hp.ne_zero))
  have h' := OrdinaryML.sec5_1_torsion_count_proof p r 0 s 0 (Nat.card f.ker)
    hp.two_le h le_rfl (by simpa using hbound)
  exact h'.1.ge

end TorsionCount
end OrdinaryML.Honest
