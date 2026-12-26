-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.World
public import OrdinaryML.Proofs.LocalEquations
public import OrdinaryML.Proofs.AlgebraicTuple
public import OrdinaryML.Proofs.GoodPoly
import OrdinaryML.Proofs.Stage2

/-!
# Applications derived from the sourced inputs

* `Arith.exists_isogeny_to_product` (§6, proof of Prop. 6.1): from `InClass`, isogeny reversal
  [PR §2] and finite-coefficient descent of the supplied morphism, its points and closed images,
  over one finitely generated `K'` (no finite extension is needed).
* `Arith.finrank_ptField_le_orbit` (§7.1): for a group defined over K, the degree of the field of a torsion point over
  `K^perf` is at most its number of conjugates, via its coordinate tuple.
* `CitedLocal.local_embedding` (§6): the local embedding of Proposition 6.1, from one local
  witness: `P(F) = 0` on formal points (GM Fact 3.1 transferred along `ιF`), torsion-freeness
  (torsion is over `k̄`, reduction), integrality of division points (Z Lemma 4.18).
-/

open Polynomial

namespace OrdinaryML

namespace SAWorld

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]

omit [IsAlgClosed L] in
/-- `K ⊆ K^perf`. -/
public theorem le_perfSub (K : Subfield L) : K ≤ perfSub K :=
  fun x hx => (perfectClosure K L).algebraMap_mem ⟨x, hx⟩

namespace Arith

/-- §6, proof of Prop. 6.1. Use descent of the reverse isogeny to a finitely
generated extension. Return the isogeny, the ordinary and constant factors,
the product's field of definition and the point and image properties. -/
public theorem exists_isogeny_to_product {W : SAWorld p L} (Ar : W.Arith) :
    ∀ G K, SubfieldFG K → Ar.DefOver K G → W.InClass G →
      ∃ (K' : Subfield L) (A C : W.Obj) (g : W.Hom G (W.prod A C)), K ≤ K' ∧ SubfieldFG K' ∧
        W.IsIsogeny g ∧ W.IsOrdinary A ∧ W.IsConstant C ∧ Ar.DefOver K' (W.prod A C) ∧
        (∀ x ∈ Ar.Rat (perfSub K') G, W.hom g x ∈ Ar.Rat (perfSub K') (W.prod A C)) ∧
        ∀ X ∈ Ar.ClosedOver K' G, closure (W.hom g '' X) ∈ Ar.ClosedOver K' (W.prod A C) := by
  intro G K hK _ hG
  obtain ⟨A, C, f, hA, hC, hfs, hfk⟩ := hG
  obtain ⟨g, n, -, hgs, hgk, -⟩ := W.exists_isogeny_reverse f hfs hfk
  obtain ⟨K', hKK', hK', -, hdef, hg⟩ := Ar.exists_fg_hom K hK g
  exact ⟨K', A, C, g, hKK', hK', ⟨hgs, hgk⟩, hA, hC, hdef,
    Ar.hom_rat K' g hg (perfSub K') (le_perfSub K'), Ar.closure_image_closedOver K' g hg⟩

/-- §7.1. For a group defined over K and a torsion point, the degree of its field over `K^perf` is at most its number of
conjugates under `Aut(L/K^perf)`. -/
public theorem finrank_ptField_le_orbit {W : SAWorld p L} (Ar : W.Arith) :
    ∀ K G, Ar.DefOver K G → ∀ x : W.Pt G, IsOfFinAddOrder x →
      (Module.finrank (perfSub K) (Ar.ptField (perfSub K) G x) : ℕ∞) ≤
        (Set.range fun σ : L ≃ₐ[perfSub K] L => Ar.act (perfSub K) G σ x).encard := by
  intro K G hg x ht
  let _ : PerfectField (perfSub K) := inferInstanceAs (PerfectField (perfectClosure K L))
  have hg' := Ar.defOver_mono _ _ G (le_perfSub K) hg
  exact tuple_degree_le_point_orbit x (Ar.coords (perfSub K) G)
    (fun σ y => Ar.act (perfSub K) G σ y) (Ar.isAlgebraic_coords _ _ hg' x ht)
    (fun σ i => congrFun (Ar.coords_act _ _ hg' σ x) i)

end Arith

/-- §6: polynomial evaluation commutes with an intertwining homomorphism. -/
public theorem aeval_intertwine {M N : Type*} [AddCommGroup M] [AddCommGroup N] (ι : M →+ N)
    (F : AddMonoid.End M) (φ : AddMonoid.End N) (h : ∀ x, ι (F x) = φ (ι x)) (P : ℤ[X]) (x : M) :
    ι (aeval F P x) = aeval φ P (ι x) := by
  have hn (i : ℕ) : ι ((⇑F)^[i] x) = (⇑φ)^[i] (ι x) := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply', h, ih]
  simp only [aeval_add_end_apply, map_sum, map_zsmul, hn]

namespace CitedLocal

/-- §6. The local embedding of Proposition 6.1, derived from one local witness. -/
public theorem local_embedding.{u} {W : SAWorld.{u} p L} {Ar : W.Arith} (hloc : W.CitedLocal Ar) :
    ∀ K, SubfieldFG K → (K : Set L).Infinite → ∀ (A C : W.Obj), W.IsOrdinary A →
    W.IsConstant C → Ar.DefOver K (W.prod A C) →
    ∀ S : Finset (Ar.Rat (perfSub K) (W.prod A C)),
    ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : CharP k p) (_ : TopologicalSpace k)
      (_ : DiscreteTopology k) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharP Ω p)
      (W' : SAWorld.{u} p Ω) (G' : W'.Obj) (Λ : LocalModel p k (W'.Pt G'))
      (ψ : Ar.Rat (perfSub K) (W.prod A C) →+ W'.Pt G') (Int : AddSubgroup (W'.Pt G'))
      (R : Type) (_ : AddCommGroup R) (_ : Finite R) (red : Int →+ R)
      (bc : Set (W.Pt (W.prod A C)) → Set (W'.Pt G')),
      W'.Cited ∧
      (∃ P : ℤ[X], P.Monic ∧
        (∀ ζ : ℂ, aeval ζ P = 0 → ‖ζ‖ = (Fintype.card k : ℝ) ∨ ‖ζ‖ ^ 2 = (Fintype.card k : ℝ)) ∧
        aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0) ∧
      (∀ x : Λ.FP, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0) ∧
      Function.Injective ψ ∧ (∀ s ∈ S, ψ s ∈ Int) ∧
      (∀ x n, n ≠ (0 : ℤ) → ψ (n • x) ∈ Int → ψ x ∈ Int) ∧
      (∀ y : Int, red y = 0 ↔ (y : W'.Pt G') ∈ Set.range Λ.emb) ∧
      ∀ X ∈ Ar.ClosedOver K (W.prod A C), IsClosed (bc X) ∧
        (IsIrreducible X → IsIrreducible (bc X)) ∧
        (∀ x, ψ x ∈ bc X ↔ (x : W.Pt (W.prod A C)) ∈ X) ∧
        (∀ T : Set (Ar.Rat (perfSub K) (W.prod A C)), Subtype.val '' T ⊆ X →
          X ⊆ closure (Subtype.val '' T) → bc X ⊆ closure (ψ '' T)) ∧
        (IsIrreducible X → W'.IsZSpecial (bc X) → W.IsZSpecial X) := by
  intro K hK hKi A C hA hC hdef S
  obtain ⟨w⟩ := hloc.local_witness K hK hKi A C hA hC hdef S
  let _ := w.instField; let _ := w.instFintype; have _ := w.instCharP; let _ := w.instTop
  have _ := w.instDiscrete; let _ := w.instFieldΩ; have _ := w.instAlgClosedΩ
  have _ := w.instCharPΩ; let _ := w.instR; have _ := w.instRFinite; let _ := w.instRk
  obtain ⟨P, hPm, hroots, hP⟩ := w.frobenius_poly
  refine ⟨w.k, w.instField, w.instFintype, w.instCharP, w.instTop, w.instDiscrete, w.Ω,
    w.instFieldΩ, w.instAlgClosedΩ, w.instCharPΩ, w.W', w.W'.prod w.A' w.C', w.Λ, w.ψ, w.IntR,
    w.R, w.instR, w.instRFinite, w.red, w.bc, w.cited', ⟨P, hPm, hroots, ?_⟩, ?_, w.ψ_injective,
    w.mem_IntR_of_mem_S, ?_, w.red_eq_zero_iff, fun X hX => ⟨w.isClosed_bc X hX,
      w.isIrreducible_bc X hX, w.mem_bc_iff X hX, w.bc_subset_closure X hX, fun _ hsp => ?_⟩⟩
  · -- `P(F) = 0`: transfer GM Fact 3.1 along the injective `ιF`, which intertwines `F` and `φ`.
    ext x
    apply w.ιF_injective
    rw [AddMonoid.End.zero_apply, map_zero,
      aeval_intertwine w.ιF _ (show AddMonoid.End (w.W'.Pt w.Gk) from w.W'.hom w.φ) w.ιF_frob, hP,
      AddMonoid.End.zero_apply]
  · -- Torsion-freeness: a torsion formal point is an integral `k̄`-point, where reduction is
    -- injective, and formal points reduce to `0`.
    intro x n hn hx
    apply w.ιF_injective
    have ht : IsOfFinAddOrder (w.ιF x) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, by rw [← map_nsmul, hx,
        map_zero]⟩
    have h := w.redk_injOn
      (show ((⟨w.ιF x, w.ιF_mem_GkR x⟩ : w.GkR) : w.W'.Pt w.Gk) ∈ w.GkBar from
        w.torsion_mem_GkBar _ ht)
      (show ((0 : w.GkR) : w.W'.Pt w.Gk) ∈ w.GkBar from w.GkBar.zero_mem)
      (by rw [w.redk_ιF, map_zero])
    rw [map_zero]
    exact congrArg Subtype.val h
  · -- Division points of integral points are integral [Z Lemma 4.18; `Q ∩ K^perf = R_∞`].
    intro x n hn hx
    apply w.mem_IntR_of_mem_IntQ _ (w.ψ_mem_PerfPts x)
    apply w.mem_IntQ_of_zsmul _ n hn
    rw [← map_zsmul]
    exact w.IntR_le_IntQ hx
  · -- Specialness descends along the two base changes of one `X₀` over `K̄₀` [Z Lemma 3.4 twice].
    obtain ⟨X₀, hL, hΩ⟩ := w.exists_sub₀ X hX
    rw [← hL]
    rw [← hΩ] at hsp
    exact (w.zSp₀_iff_L X₀).1 ((w.zSp₀_iff_Ω X₀).2 hsp)

end CitedLocal

end SAWorld

/-- §3.1, last paragraph, for a general local setup: if an injective `F`-equivariant additive map
`ιF` sends the formal points into a group on which `φ` is killed by a monic `P` whose complex
roots have absolute value `q` or `√q` ([GM Fact 3.1] for the Frobenius of the special fibre), then
`F` is killed by a good polynomial (the hypothesis of Lemma 5.2). -/
public theorem LocalModel.exists_goodPoly_of_embedding {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Fintype k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k] {Pt : Type}
    [AddCommGroup Pt] [TopologicalSpace Pt] (Λ : LocalModel p k Pt) {N : Type*} [AddCommGroup N]
    (φ : AddMonoid.End N) (ιF : Λ.FP →+ N) (hι : Function.Injective ιF)
    (hF : ∀ x, ιF (Λ.frob x) = φ (ιF x)) (P : ℤ[X]) (hPm : P.Monic)
    (hroots : ∀ ζ : ℂ, aeval ζ P = 0 →
      ‖ζ‖ = (Fintype.card k : ℝ) ∨ ‖ζ‖ ^ 2 = (Fintype.card k : ℝ))
    (hP : aeval φ P = 0) :
    ∃ P : ℤ[X], IsGoodPoly P ∧ aeval (show AddMonoid.End Λ.FP from Λ.frob.toAddMonoidHom) P = 0 := by
  refine ⟨P, isGoodPoly_of_roots P (Fintype.card k) Fintype.one_lt_card hPm hroots, ?_⟩
  ext x
  apply hι
  rw [SAWorld.aeval_intertwine ιF _ φ hF P x, hP, AddMonoid.End.zero_apply,
    AddMonoid.End.zero_apply, map_zero]

end OrdinaryML
