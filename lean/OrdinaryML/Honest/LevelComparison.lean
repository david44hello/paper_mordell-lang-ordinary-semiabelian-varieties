-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.AffineModel
public import OrdinaryML.Honest.PairReduction

/-!
# Comparing the formal groups over all finite levels

The input from [Z, 4.10–4.11] is over the original ring. Its coordinate
series are fixed before the level is chosen. Their evaluation at level n
uses the map t ↦ T^(q^n). Compatibility with the transition on points
and the passage to the union of the levels are proved below.
-/
@[expose] public section
namespace OrdinaryML.Honest

variable {k : Type} [Field k] [Fintype k] {g : ℕ} {Φ : FormalGroupLaw k (Fin g)}

namespace FormalPointsInf
variable {D : Type} [AddCommGroup D]
  (f : ℕ → FormalPointsR Φ →+ D)
  (step : ∀ n z, f (n + 1) (FormalPointsR.frobR Φ z) = f n z)

include step in
theorem advance (n m : ℕ) (x : FormalPointsR Φ) :
    f (n + m) ((⇑(FormalPointsR.frobR Φ))^[m] x) = f n x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc, Function.iterate_succ_apply', step, ih]

include step in
theorem agree {n m : ℕ} {x y : FormalPointsR Φ}
    (h : (⇑(FormalPointsR.frobR Φ))^[m] x = (⇑(FormalPointsR.frobR Φ))^[n] y) :
    f n x = f m y := by
  rw [← advance f step n m x, h, add_comm n m, advance f step]

/-- Glue maps on the individual levels using their compatibility at a
common higher level. -/
noncomputable def descend : FormalPointsInf Φ →+ D where
  toFun := Quotient.lift (fun a => f a.1 a.2) (by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    exact agree f step (n := n) (m := m) (x := x) (y := y) h)
  map_zero' := map_zero (f 0)
  map_add' := by
    intro x y
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    change f (a.1 + b.1) ((⇑(FormalPointsR.frobR Φ))^[b.1] a.2 +
      (⇑(FormalPointsR.frobR Φ))^[a.1] b.2) = f a.1 a.2 + f b.1 b.2
    rw [map_add, advance f step, add_comm a.1 b.1, advance f step]

/-- Separatedness at each level suffices for injectivity on the union.
Every target point must be represented at some finite level. -/
noncomputable def identify (inj : ∀ n, Function.Injective (f n))
    (cover : ∀ d : D, ∃ n z, f n z = d) : FormalPointsInf Φ ≃+ D :=
  AddEquiv.ofBijective (descend f step) (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
      change f a.1 a.2 = f b.1 b.2 → mk a.1 a.2 = mk b.1 b.2
      intro h
      apply mk_eq_iff.mpr
      apply inj (a.1 + b.1)
      rw [advance f step, add_comm a.1 b.1, advance f step, h]
    · intro d
      obtain ⟨n, z, hz⟩ := cover d
      exact ⟨mk n z, hz⟩)

end FormalPointsInf

/-- Evaluate a series with coefficients in the original complete DVR
at a finite level, in its own local parameter. -/
noncomputable def atRoot {d : ℕ} (n : ℕ) (s : MvPowerSeries (Fin d) (PowerSeries k))
    (z : Fin d → PowerSeries k) : PowerSeries k :=
  MvPowerSeries.subst (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ n)) z) (packRingHom s)

theorem atRoot_succ (n : ℕ) (s : MvPowerSeries (Fin g) (PowerSeries k))
    (z : FormalPointsR Φ) :
    atRoot (n + 1) s (FormalPointsR.frobR Φ z).val = (atRoot n s z.val) ^ Fintype.card k := by
  have h : (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ (n + 1)))
      (FormalPointsR.frobR Φ z).val : Fin (g + 1) → PowerSeries k) =
      fun i => (Fin.cons (PowerSeries.X ^ (Fintype.card k ^ n)) z.val i) ^ Fintype.card k := by
    funext i
    cases i using Fin.cases with
    | zero => simp [pow_succ, pow_mul]
    | succ i => simp only [Fin.cons_succ]; rfl
  unfold atRoot
  rw [h, subst_pow_card _ (Chart.cons_zero
    (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)])
    z.zero_const)]

/-- Evaluation of the varying formal law in the same parameter set as
its special fibre. This operation need not be the constant addition. -/
noncomputable def lawValue (Ψ : FormalGroupLaw (PowerSeries k) (Fin g))
    (n : ℕ) (x y : FormalPointsR Φ) (i : Fin g) : PowerSeries k :=
  atRoot n (MvPowerSeries.renameEquiv _ finSumFinEquiv (Ψ.F i))
    ((Sum.elim x.val y.val) ∘ finSumFinEquiv.symm)

/-- A single change of parameters over R, in the direction from the
constant special fibre to the given law. Only the evaluation of the
inverse identities and the homomorphism identity on complete DVRs is
needed. The series (including their inverses) do not depend on n. -/
structure IntegralChange (Φ : FormalGroupLaw k (Fin g))
    (Ψ : FormalGroupLaw (PowerSeries k) (Fin g)) where
  forward : Fin g → MvPowerSeries (Fin g) (PowerSeries k)
  backward : Fin g → MvPowerSeries (Fin g) (PowerSeries k)
  good : ∀ n (x : FormalPointsR Φ) i, PowerSeries.constantCoeff (atRoot n (forward i) x.val) = 0
  goodInv : ∀ n (x : FormalPointsR Φ) i, PowerSeries.constantCoeff (atRoot n (backward i) x.val) = 0
  left : ∀ n (x : FormalPointsR Φ) i,
    atRoot n (backward i) (fun j => atRoot n (forward j) x.val) = x.val i
  right : ∀ n (x : FormalPointsR Φ) i,
    atRoot n (forward i) (fun j => atRoot n (backward j) x.val) = x.val i
  hom : ∀ n (x y : FormalPointsR Φ) (i : Fin g),
    atRoot n (forward i) (x + y).val =
      lawValue Ψ n (Φ := Φ) ⟨_, good n x⟩ ⟨_, good n y⟩ i

namespace IntegralChange
variable {Ψ : FormalGroupLaw (PowerSeries k) (Fin g)} (c : IntegralChange Φ Ψ)

noncomputable def eval (n : ℕ) : FormalPointsR Φ ≃ FormalPointsR Φ where
  toFun x := ⟨_, c.good n x⟩
  invFun x := ⟨_, c.goodInv n x⟩
  left_inv x := FormalPointsR.ext (c.left n x)
  right_inv x := FormalPointsR.ext (c.right n x)

theorem natural (n : ℕ) (x : FormalPointsR Φ) :
    c.eval (n + 1) (FormalPointsR.frobR Φ x) = FormalPointsR.frobR Φ (c.eval n x) :=
  FormalPointsR.ext fun i => atRoot_succ n (c.forward i) x

end IntegralChange
end OrdinaryML.Honest
