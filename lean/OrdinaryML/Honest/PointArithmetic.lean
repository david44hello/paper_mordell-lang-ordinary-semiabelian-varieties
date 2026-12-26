-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.FieldAtlas
public import OrdinaryML.Honest.FiniteOrbit
public import OrdinaryML.Honest.WeilDifference

/-! # Arithmetic of points in the model used in §§6–7 -/
@[expose] public section
namespace OrdinaryML.Honest
namespace FieldAtlas

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
    {G : SemiabelianVariety L} {V : FieldModel G} {K : Subfield L} (U : FieldAtlas V)

omit [Fact p.Prime] [CharP L p] in
theorem torsion_algebraic (h : V.D ≤ K)
    (hm : ∀ n : ℕ, n ≠ 0 → {z : G.RationalPoints | n • z = 0}.Finite)
    (x : G.RationalPoints) (hx : IsOfFinAddOrder x) (i : Fin (U.count + U.size)) :
    IsAlgebraic K (U.coords x i) := by
  obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  apply algebraic_of_finite_orbit
  apply ((hm n hn.ne').image (fun y => U.coords y i)).subset
  rintro _ ⟨σ, rfl⟩
  refine ⟨V.act K σ x, ?_, congrFun (U.coords_act h σ x) i⟩
  change n • V.act K σ x = 0
  rw [← map_nsmul, hz, map_zero]

include U in
omit [Fact p.Prime] [CharP L p] in
theorem rational_of_fixed (h : V.D ≤ K) [PerfectField K] (x : G.RationalPoints)
    (hx : ∀ σ : L ≃ₐ[K] L, V.act K σ x = x) : x ∈ V.rational K := by
  apply (U.rational_iff h x).mpr
  intro i
  have hf (σ : L ≃ₐ[K] L) : σ (U.coords x i) = U.coords x i := by
    rw [← congrFun (U.coords_act h σ x) i, hx]
  obtain ⟨a, ha⟩ := fixed_in_base (K := K) _ hf
  exact ha ▸ a.property

include U in
omit [Fact p.Prime] [CharP L p] in
theorem rational_of_perfect_fixed (h : V.D ≤ K) (x : G.RationalPoints)
    (hx : ∀ σ : L ≃ₐ[perfSub K] L, V.act (perfSub K) σ x = x) :
    x ∈ V.rational (perfSub K) := by
  let _ : PerfectField (perfSub K) := inferInstanceAs (PerfectField (perfectClosure K L))
  exact U.rational_of_fixed (K := perfSub K)
    (fun z hz => (perfectClosure K L).algebraMap_mem ⟨z, h hz⟩) x hx

include U in
omit [Fact p.Prime] [CharP L p] [IsAlgClosed L] in
theorem finite_points (h : V.D ≤ K) (hk : (K : Set L).Finite) : Finite (V.rational K) := by
  have : Finite K := hk.to_subtype
  let f : V.rational K → Fin (U.count + U.size) → K :=
    fun x i => ⟨U.coords x.val i, (U.rational_iff h x.val).mp x.property i⟩
  refine Finite.of_injective f fun x y he => Subtype.ext (U.injective ?_)
  exact funext fun i => congrArg Subtype.val (congrFun he i)

omit [Fact p.Prime] [CharP L p] [IsAlgClosed L] in
theorem finite_perf_eq (hk : (K : Set L).Finite) : perfSub K = K := by
  let _ : Finite K := hk.to_subtype
  let _ : PerfectField K := PerfectField.ofFinite
  have hb : perfectClosure K L = ⊥ :=
    IntermediateField.eq_bot_of_isPurelyInseparable_of_isSeparable _
  ext z
  change z ∈ perfectClosure K L ↔ z ∈ K
  rw [hb, IntermediateField.mem_bot]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩

theorem finite_order {M : Type} [AddCommGroup M] (H : AddSubgroup M) [Finite H]
    (x : M) (hx : x ∈ H) : IsOfFinAddOrder x :=
  H.subtype.isOfFinAddOrder (isOfFinAddOrder_of_finite (⟨x, hx⟩ : H))

include U in
omit [Fact p.Prime] [CharP L p] [IsAlgClosed L] in
theorem finite_torsion (h : V.D ≤ K) (hk : (K : Set L).Finite)
    (x : G.RationalPoints) (hx : x ∈ V.rational (perfSub K)) : IsOfFinAddOrder x := by
  rw [finite_perf_eq hk] at hx
  let _ := U.finite_points h hk
  exact finite_order (V.rational K) x hx

end FieldAtlas
end OrdinaryML.Honest
