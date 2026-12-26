-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.PointArithmetic
public import OrdinaryML.Honest.FieldDescent
public import OrdinaryML.Honest.WorldDefs

/-!
# Realizing the arithmetic interface of §§6–7

The geometric inputs are individual models with affine covers, finite
presentation descent of a single closed set or morphism, and flat base
change of closed images. The point subgroups, coordinates, action,
simultaneous field choices and fixed-point argument are constructed here.
-/
@[expose] public section
namespace OrdinaryML.Honest
open SemiabelianVariety

variable {L : Type} [Field L] {G H : SemiabelianVariety L} {K E : Subfield L}

theorem fg_sup (hK : SubfieldFG K) (hE : SubfieldFG E) : SubfieldFG (K ⊔ E) := by
  classical
  obtain ⟨s, rfl⟩ := hK
  obtain ⟨t, rfl⟩ := hE
  exact ⟨s ∪ t, by rw [Finset.coe_union, Subfield.closure_union]⟩

theorem fg_range {n : ℕ} (v : Fin n → L) : SubfieldFG (Subfield.closure (Set.range v)) := by
  obtain ⟨s, hs⟩ := (Set.finite_range v).exists_finset_coe
  exact ⟨s, by rw [hs]⟩

/-- Finitely many individual fields of definition have a common
finitely generated overfield. The index set may be empty. -/
theorem fg_joint {α : Type} (s : Finset α) (P : Subfield L → α → Prop)
    (mono : ∀ {E D : Subfield L}, E ≤ D → ∀ x, P E x → P D x)
    (exists_fg : ∀ x ∈ s, ∃ E, SubfieldFG E ∧ P E x) (hK : SubfieldFG K) :
    ∃ E, K ≤ E ∧ SubfieldFG E ∧ ∀ x ∈ s, P E x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨K, le_rfl, hK, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨B, hb, hxb⟩ := exists_fg x (Finset.mem_insert_self _ _)
    obtain ⟨C, hkc, hc, hs⟩ := ih (fun y hy => exists_fg y (Finset.mem_insert_of_mem hy))
    refine ⟨B ⊔ C, hkc.trans le_sup_right, fg_sup hb hc, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact mono le_sup_left _ hxb
    · exact mono le_sup_right _ (hs y hy)

/-- Finite presentation descent [Stacks, Tags 01ZB, 01ZM] for a single
closed set and a single morphism. The last entry uses the underlying
closed set of a scheme-theoretic image and flat base change [Tag 081I].
The choice of base model is part of the data. -/
structure Descent (L : Type) [Field L] where
  model : ∀ G : SemiabelianVariety L, FieldModel G
  atlas : ∀ G, FieldAtlas (model G)
  closed : ∀ G (X : Set G.RationalPoints), IsClosed X →
    ∃ E, SubfieldFG E ∧ X ∈ (model G).closedOver E
  morphism : ∀ K, SubfieldFG K → ∀ {G H} (f : SemiabelianVariety.Hom G H),
    ∃ E, K ≤ E ∧ SubfieldFG E ∧ (model G).definedHom (model H) E f
  image : ∀ K {G H} (f : SemiabelianVariety.Hom G H),
    (model G).definedHom (model H) K f → ∀ X ∈ (model G).closedOver K,
      closure (mapPoints f '' X) ∈ (model H).closedOver K

namespace Descent
variable (D : Descent L)

theorem point (G : SemiabelianVariety L) (x : G.RationalPoints) :
    ∃ E, SubfieldFG E ∧ x ∈ (D.model G).rational E := by
  let v := (D.atlas G).coords x
  let F := Subfield.closure (Set.range v)
  refine ⟨(D.model G).D ⊔ F, fg_sup (D.model G).fg (fg_range v), ?_⟩
  apply ((D.atlas G).rational_iff le_sup_left x).mpr
  intro i
  exact (show F ≤ (D.model G).D ⊔ F from le_sup_right)
    (Subfield.subset_closure (Set.mem_range_self (f := v) i))

theorem common (hK : SubfieldFG K) (G : SemiabelianVariety L)
    (Xs : Finset (Set G.RationalPoints)) (xs : Finset G.RationalPoints)
    (hc : ∀ X ∈ Xs, IsClosed X) :
    ∃ E, K ≤ E ∧ SubfieldFG E ∧ (D.model G).D ≤ E ∧
      (∀ X ∈ Xs, X ∈ (D.model G).closedOver E) ∧ ∀ x ∈ xs, x ∈ (D.model G).rational E := by
  obtain ⟨B, hb, hB, hX⟩ := fg_joint Xs (fun E X => X ∈ (D.model G).closedOver E)
    (fun h _ hx => (D.model G).closedOver_mono h hx)
    (fun X hx => D.closed G X (hc X hx)) (fg_sup hK (D.model G).fg)
  obtain ⟨C, hbc, hC, hx⟩ := fg_joint xs (fun E x => x ∈ (D.model G).rational E)
    (fun h _ hx => (D.model G).rational_mono h hx) (fun x _ => D.point G x) hB
  exact ⟨C, le_sup_left.trans (hb.trans hbc), hC, le_sup_right.trans (hb.trans hbc),
    fun X h => (D.model G).closedOver_mono hbc (hX X h), hx⟩

variable (p : ℕ) [Fact p.Prime] [IsAlgClosed L] [CharP L p]

noncomputable def arithmetic (F : SemiabelianFoundations p L) :
    (F.toSAWorld p L).Arith where
  DefOver K G := (D.model G).D ≤ K
  ClosedOver K G := (D.model G).closedOver K
  Rat K G := (D.model G).rational K
  act K G := (D.model G).act K
  chartDim _ G := (D.atlas G).count + (D.atlas G).size
  coords _ G := (D.atlas G).coords
  HomDefOver K {G H} := (D.model G).definedHom (D.model H) K
  isClosed_of_closedOver _ _ _ h := h.1
  defOver_mono _ _ _ h g := g.trans h
  closedOver_mono _ _ G _ h hx := (D.model G).closedOver_mono h hx
  rat_mono _ _ G h := (D.model G).rational_mono h
  exists_fg _ h := D.common h
  act_mul _ G h := (D.model G).act_mul h
  act_rat _ G h := (D.model G).act_rat h
  act_closedOver _ G _ := (D.model G).act_closedOver
  rat_perf_of_fixed _ G h x _ := (D.atlas G).rational_of_perfect_fixed h x
  coords_act _ G h := (D.atlas G).coords_act h
  isAlgebraic_coords _ G h := (D.atlas G).torsion_algebraic h (F.weil.finite_torsion G)
  isOfFinAddOrder_of_finite _ G h := (D.atlas G).finite_torsion h
  exists_fg_hom K h _ _ f := by
    obtain ⟨E, he, hE, hf⟩ := D.morphism K h f
    obtain ⟨ha, hb, g, hg⟩ := hf
    exact ⟨E, he, hE, ha, hb, ha, hb, g, hg⟩
  hom_rat _ {G H} _ hf _ h := (D.model G).hom_rat (D.model H) hf h
  closure_image_closedOver K := D.image K

end Descent
end OrdinaryML.Honest
