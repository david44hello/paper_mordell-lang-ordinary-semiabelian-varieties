-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.LevelComparison
public import OrdinaryML.FormalProduct

/-! # Formal points of the product in §6 -/
@[expose] public section
namespace OrdinaryML.Honest
namespace FormalPointsInf

variable {k : Type} [Field k] [Fintype k] {g d : ℕ}
    {Φ : FormalGroupLaw k (Fin g)} {Ψ : FormalGroupLaw k (Fin d)}
    {P : FormalGroupLaw k (Fin (g+d))}

noncomputable def level (Φ : FormalGroupLaw k (Fin g)) : ℕ → FormalPointsR Φ →+ FormalPointsInf Φ
  | 0 => ofR
  | n + 1 => frobInf.symm.toAddMonoidHom.comp (level Φ n)

theorem level_eq (n : ℕ) (x : FormalPointsR Φ) : level Φ n x = mk n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [level, AddMonoidHom.comp_apply, ih]; rfl

theorem level_step (n : ℕ) (x : FormalPointsR Φ) :
    level Φ (n + 1) (FormalPointsR.frobR Φ x) = level Φ n x := by
  rw [level_eq, level_eq, mk_eq_iff, Function.iterate_succ_apply]

theorem level_inj (n : ℕ) : Function.Injective (level Φ n) := by
  intro x y h
  rw [level_eq, level_eq, mk_eq_iff] at h
  exact (FormalPointsR.frobR_injective Φ).iterate n h

omit [Fintype k] in
theorem block_add (hp : P.F = FormalData.prodLaw Φ.F Ψ.F) (x y : FormalPointsR P) :
    (∀ i, (x + y).val (Fin.castAdd d i) =
      (FormalPointsR.val ((⟨x.val ∘ Fin.castAdd d, fun _ => x.zero_const _⟩ : FormalPointsR Φ) +
        ⟨y.val ∘ Fin.castAdd d, fun _ => y.zero_const _⟩)) i) ∧
    (∀ i, (x + y).val (Fin.natAdd g i) =
      (FormalPointsR.val ((⟨x.val ∘ Fin.natAdd g, fun _ => x.zero_const _⟩ : FormalPointsR Ψ) +
        ⟨y.val ∘ Fin.natAdd g, fun _ => y.zero_const _⟩)) i) := by
  constructor
  · intro i
    simp only [FormalPointsR.val_add, hp, FormalData.prodLaw, Fin.append_left, FormalData.prodVarsL]
    exact FormalData.subst_block _ _ _ x.zero_const y.zero_const _
  · intro i
    simp only [FormalPointsR.val_add, hp, FormalData.prodLaw, Fin.append_right, FormalData.prodVarsR]
    exact FormalData.subst_block _ _ _ x.zero_const y.zero_const _

noncomputable def blocks (hp : P.F = FormalData.prodLaw Φ.F Ψ.F) :
    FormalPointsR P ≃+ FormalPointsR Φ × FormalPointsR Ψ where
  toFun x := (⟨x.val ∘ Fin.castAdd d, fun _ => x.zero_const _⟩,
    ⟨x.val ∘ Fin.natAdd g, fun _ => x.zero_const _⟩)
  invFun z := ⟨Fin.append z.1.val z.2.val, FormalData.appended_zero z.1.zero_const z.2.zero_const⟩
  left_inv x := by
    apply FormalPointsR.ext
    intro i
    cases i using Fin.addCases <;> simp
  right_inv z := by
    apply Prod.ext <;> apply FormalPointsR.ext <;> intro i <;> simp
  map_add' x y :=
    Prod.ext (FormalPointsR.ext (block_add hp x y).1) (FormalPointsR.ext (block_add hp x y).2)

noncomputable def pairLevel (hp : P.F = FormalData.prodLaw Φ.F Ψ.F) (n : ℕ) :
    FormalPointsR P →+ FormalPointsInf Φ × FormalPointsInf Ψ :=
  ((level Φ n).prodMap (level Ψ n)).comp (blocks hp).toAddMonoidHom

/-- The coordinate projections give the equivalence also over the
union. For surjectivity move the representatives to the sum of
their two levels, and concatenate their coordinates there. -/
noncomputable def projections (hp : P.F = FormalData.prodLaw Φ.F Ψ.F) :
    FormalPointsInf P ≃+ FormalPointsInf Φ × FormalPointsInf Ψ :=
  identify (pairLevel hp)
    (fun n x => Prod.ext (level_step n (blocks hp x).1) (level_step n (blocks hp x).2))
    (fun n => (Prod.map_injective.2 ⟨level_inj n, level_inj n⟩).comp (blocks hp).injective)
    (by
      rintro ⟨x, y⟩
      induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
      refine ⟨a.1 + b.1, (blocks hp).symm
        ((⇑(FormalPointsR.frobR Φ))^[b.1] a.2, (⇑(FormalPointsR.frobR Ψ))^[a.1] b.2), ?_⟩
      simp only [pairLevel, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply]
      apply Prod.ext
      · exact (advance (level Φ) level_step a.1 b.1 a.2).trans (level_eq a.1 a.2)
      · change level Ψ (a.1 + b.1) ((⇑(FormalPointsR.frobR Ψ))^[a.1] b.2) = mk b.1 b.2
        rw [add_comm a.1 b.1, advance _ level_step, level_eq])

end FormalPointsInf
end OrdinaryML.Honest
