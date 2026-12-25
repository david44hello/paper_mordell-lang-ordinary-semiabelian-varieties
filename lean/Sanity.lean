-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
-- version 0.40 (20261221) trivial model of every interface structure: the hypotheses are satisfiable

public import OrdinaryML
public import OrdinaryML.Honest.SanityHonest
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Sanity: the hypothesis bundles of the main theorems are jointly satisfiable

This file builds a *trivial model* of every interface structure of the formalization and applies
the main theorems to it. It shows that the hypotheses of `theorem_A`, `prop_6_1`, `lemma_5_2`,
`lemma_5_1_baseChange` (and `theorem_B`, `lemma_5_1`) are not contradictory (the theorems are not
vacuous). `theorem_A_hypotheses` and `lemma_5_2_hypotheses` state the hypothesis bundles alone,
so they do not depend on the proofs of the main theorems.

* `trivialFormalData p Pt : FormalData p (ZMod p) Pt` has `g = 0`, `𝒫(R_∞) = 𝒫(R) = Unit`,
  Frobenius the identity.
* `localOfFormal` completes formal data with `g = 0` and one formal point, on a one-point space,
  to a `LocalModel`: every set is defined over level `0`; `univ` is cut out by no equations and
  `∅` by the single series `H(t, Z) = 1`.
* `trivialLocalModel p : LocalModel p (ZMod p) Unit` is `localOfFormal` of `trivialFormalData`.
* `trivialWorld p L : SAWorld p L` has one object (the zero variety) with `G(L) = Unit`, all
  homomorphisms zero, every set a constant subvariety, dimension and `p`-rank `0`.
* `trivialProdLocal p L` is the local model of the witness: its formal part is *exactly*
  `FormalData.prod` of two copies of `trivialFormalData` along `pairHom` (as `Λ_formal` demands),
  so `𝒫(R_∞) = Unit × Unit`.
* `trivialArith`, `trivialCited`, `trivialCitedSec7`, `trivialGeomSec7`, `trivialWitness`,
  `trivialCitedLocal` and `trivialBaseChange` are the remaining structures in this model.

The model is degenerate on purpose: it only tests that no field of the interface is false in
every model. It says nothing about whether the fields hold for real semiabelian varieties.

Here `p` is an arbitrary prime and `L = AlgebraicClosure (ZMod p)`; the local witness is built for
every algebraically closed `L` of characteristic `p`.
-/

@[expose] public section

open Polynomial Topology
open scoped PowerSeries.WithPiTopology

namespace OrdinaryML.Sanity

/-! ## Facts about subsingleton spaces -/

section Subsingleton

variable {α : Type*} [TopologicalSpace α] [Subsingleton α]

theorem isIrreducible_of_nonempty {s : Set α} (h : s.Nonempty) : IsIrreducible s :=
  ⟨h, Set.subsingleton_of_subsingleton.isPreirreducible⟩

/-- In a subsingleton type every self-map is the identity, so it fixes every set. -/
theorem image_self_of_subsingleton {β : Type*} [Subsingleton β] (f : β → β) (s : Set β) :
    f '' s = s :=
  Set.ext fun y => ⟨fun ⟨x, hx, _⟩ => Subsingleton.elim x y ▸ hx,
    fun hy => ⟨y, hy, Subsingleton.elim _ _⟩⟩

end Subsingleton

/-! ## The good polynomial `X - 2` -/

/-- `X - 2` is good: monic, constant term `-2 ≠ 0`, and its only root `2` is not a root of
unity since `|2^n| = 2^n > 1` for `n > 0`. -/
theorem isGoodPoly_X_sub_two : IsGoodPoly (X - C 2 : ℤ[X]) := by
  refine ⟨monic_X_sub_C 2, by simp, fun ζ hζ n hn h => ?_⟩
  have hz : ζ = 2 := by
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at hζ
    simpa using hζ
  subst hz
  have h1 : ‖(2 : ℂ) ^ n‖ = 1 := by rw [h, norm_one]
  rw [norm_pow] at h1
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2] at h1
  have := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hn.ne'
  linarith

/-! ## The trivial formal data and local models -/

/-- The constant coefficient of `H(u, z)` is that of `H_0(z)`. -/
theorem coeff_zero_evalAt {k σ : Type*} [CommRing k] (u : PowerSeries k)
    (H : ℕ → MvPowerSeries σ k) (z : σ → PowerSeries k) :
    PowerSeries.coeff 0 (evalAt u H z) = PowerSeries.coeff 0 (MvPowerSeries.subst z (H 0)) := by
  simp [evalAt]

/-- The series `H(t, Z) = 1` (`H_0 = 1`, `H_i = 0` for `i > 0`). -/
noncomputable def oneSeries (k σ : Type*) [CommRing k] : ℕ → MvPowerSeries σ k :=
  fun i => if i = 0 then 1 else 0

theorem oneSeries_zero (k σ : Type*) [CommRing k] : oneSeries k σ 0 = 1 := by
  simp [oneSeries]

/-- `H(u, z) ≠ 0` for `H = 1` and no variables `Z`: its constant coefficient is `1`. -/
theorem evalAt_oneSeries_ne_zero {k σ : Type*} [Field k] [IsEmpty σ] (u : PowerSeries k)
    (z : σ → PowerSeries k) : evalAt u (oneSeries k σ) z ≠ 0 := by
  intro h
  have ha : MvPowerSeries.HasSubst z :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => isEmptyElim s
  have h0 := congrArg (PowerSeries.coeff 0) h
  rw [coeff_zero_evalAt, oneSeries_zero, ← MvPowerSeries.substAlgHom_apply ha, map_one] at h0
  simp at h0

variable (p : ℕ) [Fact p.Prime]

/-- Trivial formal data over `k = 𝔽_p` in any group `Pt`: `g = 0` formal parameters,
`𝒫(R_∞) = 𝒫(R) = 0`, Frobenius the identity, embedding zero. -/
noncomputable def trivialFormalData (Pt : Type) [AddCommGroup Pt] : FormalData p (ZMod p) Pt where
  g := 0
  FP := Unit
  instAddCommGroupFP := inferInstance
  instModuleFP := inferInstance
  emb := 0
  emb_injective := Function.injective_of_subsingleton _
  PR := ⊤
  frob := AddEquiv.refl Unit
  frob_mem _ _ := Submodule.mem_top
  exists_frob_pow_mem _ := ⟨0, Submodule.mem_top⟩
  coord := 0
  constantCoeff_coord _ _ i := i.elim0
  coord_injOn _ _ _ _ _ := Subsingleton.elim _ _
  coord_zero := rfl
  law := 0
  coord_add _ _ _ _ := funext fun i => i.elim0
  coord_frob _ _ := funext fun i => i.elim0
  continuous_coord_smul _ _ := continuous_const

/-- A local model on a one-point space from formal data with no formal parameters and one formal
point: every set is defined over level `0`, the level coordinates are the coordinates, `univ` is
cut out by no equations and `∅` by the single series `H = 1`. -/
noncomputable def localOfFormal {Pt : Type} [AddCommGroup Pt] [TopologicalSpace Pt]
    [DiscreteTopology Pt] [Subsingleton Pt] (Φ : FormalData p (ZMod p) Pt)
    (hg : IsEmpty (Fin Φ.g)) (hFP : Subsingleton Φ.FP) : LocalModel p (ZMod p) Pt where
  toFormalData := Φ
  noetherianSpace := inferInstance
  continuous_add_left _ := continuous_of_discreteTopology
  ClosedInf := Set.univ
  closure_mem_closedInf _ := Set.mem_univ _
  LevelClosed _ := Set.univ
  exists_level _ _ := ⟨0, Set.mem_univ _⟩
  levCoord _ := Φ.coord
  levCoord_zero _ _ := rfl
  levCoord_succ _ _ _ := funext fun i => (hg.1 i).elim
  levCoord_frob _ _ _ := funext fun i => (hg.1 i).elim
  expansion a Y _ := by
    have := hg
    have hPR : ∀ x : Φ.FP, (⇑Φ.frob)^[a] x ∈ Φ.PR := fun x => by
      rw [← @Subsingleton.elim _ hFP 0 ((⇑Φ.frob)^[a] x)]
      exact Φ.PR.zero_mem
    by_cases h : (0 : Pt) ∈ Y
    · -- `Y = univ`: no equations
      refine ⟨0, Fin.elim0, fun x => ⟨a, le_rfl, hPR x, ⟨fun _ r => r.elim0, fun _ => ?_⟩⟩⟩
      rwa [Subsingleton.elim (Φ.emb x) 0]
    · -- `Y = ∅`: the single equation `1 = 0`
      refine ⟨1, fun _ => oneSeries (ZMod p) (Fin Φ.g), fun x =>
        ⟨a, le_rfl, hPR x, ⟨fun hx => ?_, fun hall => ?_⟩⟩⟩
      · rw [Subsingleton.elim (Φ.emb x) 0] at hx
        exact absurd hx h
      · exact absurd (hall 0) (evalAt_oneSeries_ne_zero _ _)

/-- The trivial local setup: `G = 0` over `k = 𝔽_p`, `g = 0` formal parameters,
`𝒫(R_∞) = 𝒫(R) = 0`, Frobenius the identity. -/
noncomputable def trivialLocalModel : LocalModel p (ZMod p) Unit :=
  localOfFormal p (trivialFormalData p Unit) (inferInstanceAs (IsEmpty (Fin 0)))
    (inferInstanceAs (Subsingleton Unit))

/-! ## The trivial world -/

variable (L : Type) [Field L] [IsAlgClosed L] [CharP L p]

/-- The world with a single semiabelian variety, the zero variety: `G(L) = Unit`. -/
noncomputable def trivialWorld : SAWorld p L where
  Obj := Unit
  Pt _ := Unit
  instAddCommGroup _ := inferInstance
  instTopologicalSpace _ := inferInstance
  Hom _ _ := Unit
  hom _ := 0
  noetherianSpace _ := inferInstance
  t1Space _ := inferInstance
  irreducibleSpace _ := (irreducibleSpace_def Unit).2 (isIrreducible_of_nonempty Set.univ_nonempty)
  continuous_add_left _ _ := continuous_of_discreteTopology
  continuous_neg _ := continuous_of_discreteTopology
  continuous_hom _ := continuous_of_discreteTopology
  IsImmersion _ := True
  injective_of_isImmersion _ _ := Function.injective_of_subsingleton _
  isClosedEmbedding_of_isImmersion _ _ :=
    .of_continuous_injective_isClosedMap continuous_of_discreteTopology
      (Function.injective_of_subsingleton _) fun _ _ => isClosed_discrete _
  IsConstant _ := True
  ConstClosed _ := Set.univ
  isClosed_of_constClosed _ X _ := isClosed_discrete X
  univ_constClosed _ _ := Set.mem_univ _
  comp _ _ := ()
  hom_comp _ _ := AddMonoidHom.ext fun _ => rfl
  add _ _ := ()
  hom_add _ _ := AddMonoidHom.ext fun _ => rfl
  prod _ _ := ()
  fst := ()
  snd := ()
  inl := ()
  inr := ()
  hom_fst_inl _ := rfl
  hom_snd_inl _ := rfl
  hom_fst_inr _ := rfl
  hom_snd_inr _ := rfl
  hom_inl_add_inr _ := rfl
  exists_image _ := ⟨(), (), (), trivial, fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  abDim _ := 0
  pRank _ := 0
  pRank_le_abDim _ := le_rfl
  exists_complement_ranks _ _ := ⟨0, 0, rfl, rfl, le_rfl⟩
  IsTorus _ := True
  IsAbelian _ := True
  zsmulHom _ _ := ()
  hom_zsmulHom _ _ _ := rfl
  isAbelian_of_surjective _ _ _ := trivial
  finite_inter_torus_abelian _ _ _ _ _ _ := Set.toFinite _
  exists_frobenius_torus_abelian _ _ :=
    ⟨(), 1, (), (), (), (), (), trivial, trivial, trivial, fun _ => ⟨(), rfl⟩,
      Set.ext fun _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩, fun _ _ _ => ⟨(), fun _ => rfl⟩,
      fun _ => rfl, fun _ => rfl, fun _ => ⟨(), rfl⟩, Set.toFinite _⟩
  immersion_torus_abelian_split := by
    intros
    exact ⟨(), (), (), (), trivial, trivial, trivial, trivial,
      Set.ext fun _ => ⟨fun _ => ⟨⟨(), rfl⟩, ⟨(), rfl⟩⟩, fun _ => ⟨(), rfl⟩⟩⟩
  exists_torus_complement := by
    intros
    exact ⟨(), (), trivial, trivial, fun _ => ⟨(), (), rfl⟩, Set.toFinite _⟩
  exists_abelian_complement := by
    intros
    exact ⟨(), (), trivial, trivial, fun _ => ⟨(), (), rfl⟩, Set.toFinite _⟩
  isConstant_prod _ _ _ _ := trivial
  isConstant_of_isImmersion _ _ _ := trivial
  divisible _ _ _ _ := ⟨(), rfl⟩
  subset_closure_torsion_of_closed_subgroup _ _ _ x hx :=
    subset_closure ⟨hx, isOfFinAddOrder_of_finite x⟩
  subset_closure_torsion_of_constClosed _ _ _ _ x hx :=
    subset_closure ⟨hx, isOfFinAddOrder_of_finite x⟩
  isOpenMap_of_surjective _ _ _ _ := isOpen_discrete _
  isClosedMap_of_finite_ker _ _ _ _ := isClosed_discrete _
  image_ne_image_of_finite_ker _ _ X Z _ hXi _ _ hne himg := by
    have hZ : Z.Nonempty := Set.image_nonempty.1 (himg ▸ hXi.nonempty.image _)
    exact hne (hZ.eq_univ.trans hXi.nonempty.eq_univ.symm)
  image2_add_subset_closure _ X Y S T _ _ hX hY := by
    rw [closure_discrete] at hX hY ⊢
    exact Set.image2_subset hX hY
  isIrreducible_image2_add _ _ _ hX hY :=
    isIrreducible_of_nonempty (hX.nonempty.image2 hY.nonempty)
  exists_quotient _ B _ :=
    ⟨(), (), fun _ => ⟨(), rfl⟩, AddSubgroup.ext fun _ => ⟨fun _ => B.zero_mem, fun _ => rfl⟩,
      fun _ _ _ => ⟨(), fun _ => rfl⟩⟩
  exists_identityComponent _ S _ :=
    ⟨(), (), {0}, trivial, fun _ _ => S.zero_mem,
      fun _ _ => Set.mem_iUnion₂.2 ⟨0, Finset.mem_singleton_self 0, (), ⟨(), rfl⟩, rfl⟩⟩
  exists_factor _ _ _ _ := ⟨(), fun _ => rfl⟩
  isIrreducible_preimage _ _ _ _ _ := isIrreducible_of_nonempty ⟨(), (), rfl⟩
  isConstant_quotient_of_finite := by
    intros
    trivial
  constClosed_closure_image _ _ _ _ _ := Set.mem_univ _
  exists_frobenius_factor _ _ _ :=
    ⟨(), (), trivial, ⟨Function.injective_of_subsingleton _, fun _ => ⟨(), rfl⟩⟩,
      fun _ _ => Set.mem_univ _⟩
  stabQuotObj _ _ := ()
  stabQuot _ _ := ()
  stabQuot_surjective _ _ _ _ := ⟨(), rfl⟩
  mem_ker_stabQuot _ X _ _ := ⟨fun _ => image_self_of_subsingleton _ X, fun _ => rfl⟩
  exists_isogeny_reverse _ _ _ := ⟨(), 1, Nat.one_pos, fun _ => ⟨(), rfl⟩, Set.toFinite _,
    fun _ => rfl⟩

/-- The unique object of the trivial world, the zero variety. (A named constant of type
`Obj`: the literal `()` has type `Unit`, which instance search does not identify with `Obj`.) -/
def zeroObj : (trivialWorld p L).Obj := ()

instance (G : (trivialWorld p L).Obj) : Subsingleton ((trivialWorld p L).Pt G) :=
  inferInstanceAs (Subsingleton Unit)

instance (G : (trivialWorld p L).Obj) : Finite ((trivialWorld p L).Pt G) :=
  inferInstanceAs (Finite Unit)

instance (G : (trivialWorld p L).Obj) : DiscreteTopology ((trivialWorld p L).Pt G) :=
  inferInstanceAs (DiscreteTopology Unit)

/-- In the trivial world every irreducible set is special in the sense of [Z, Def. 3.1]. -/
theorem trivialWorld_isZSpecial {G : (trivialWorld p L).Obj} {X : Set ((trivialWorld p L).Pt G)}
    (hX : IsIrreducible X) : (trivialWorld p L).IsZSpecial X :=
  ⟨hX, zeroObj p L, X, (), (), trivial, Set.mem_univ _, Set.toFinite _, Set.ext fun _ =>
    ⟨fun ⟨x, hx, _⟩ => ⟨x, ⟨x, hx, rfl⟩, rfl⟩, fun ⟨_, ⟨x, hx, _⟩, _⟩ => ⟨x, hx, rfl⟩⟩⟩

/-- The cited results [PR], [Z] hold in the trivial world. -/
theorem trivialCited : (trivialWorld p L).Cited where
  manin_mumford := by
    intro _ X
    intros
    exact ⟨zeroObj p L, (), X, (), trivial, Set.toFinite _, Set.mem_univ _, Set.ext fun _ =>
      ⟨fun ⟨x, hx, _⟩ => ⟨x, ⟨x, hx, rfl⟩, rfl⟩, fun ⟨_, ⟨x, hx, _⟩, _⟩ => ⟨x, hx, rfl⟩⟩⟩
  zSpecial_of_dense_invariant _ _ _ _ _ _ _ _ hXi _ _ _ _ := trivialWorld_isZSpecial p L hXi

/-- Fields of definition in the trivial world: everything is defined over every field; charts
have no coordinates (`chartDim = 0`), so `ptField K G x = K` (the bottom intermediate field). -/
noncomputable def trivialArith : (trivialWorld p L).Arith where
  DefOver _ _ := True
  ClosedOver _ _ := Set.univ
  Rat _ _ := ⊤
  act _ _ _ := AddEquiv.refl _
  chartDim _ _ := 0
  coords _ _ _ i := i.elim0
  HomDefOver := fun _ {_ _} _ => True
  isClosed_of_closedOver _ _ X _ := isClosed_discrete X
  defOver_mono _ _ _ _ _ := trivial
  closedOver_mono _ _ _ _ _ _ := Set.mem_univ _
  rat_mono _ _ _ _ := le_rfl
  exists_fg K hK _ _ _ _ :=
    ⟨K, le_rfl, hK, trivial, fun _ _ => Set.mem_univ _, fun _ _ => AddSubgroup.mem_top _⟩
  act_mul _ _ _ _ _ _ := rfl
  act_rat _ _ _ _ _ _ := rfl
  act_closedOver _ _ _ _ X _ := image_self_of_subsingleton _ X
  rat_perf_of_fixed _ _ _ x _ _ := AddSubgroup.mem_top x
  coords_act _ _ _ _ _ := funext fun i => i.elim0
  isAlgebraic_coords _ _ _ _ _ i := i.elim0
  isOfFinAddOrder_of_finite _ _ _ _ x _ := isOfFinAddOrder_of_finite x
  exists_fg_hom := fun K hK {_ _} _ => ⟨K, le_rfl, hK, trivial, trivial, trivial⟩
  hom_rat := by
    intros
    exact AddSubgroup.mem_top _
  closure_image_closedOver := by
    intros
    exact Set.mem_univ _

/-- Dimension facts in the trivial world: every space is discrete, of dimension `≤ 0`. -/
theorem trivialGeomSec7 : (trivialWorld p L).GeomSec7 where
  krullDim_lt_top G :=
    (topologicalKrullDim_zero_of_discreteTopology _).trans_lt (by decide)
  krullDim_closure_image_le _ _ f X _ := by
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [Set.image_empty, closure_empty]
      exact le_rfl
    · have : Nonempty (TopologicalSpace.IrreducibleCloseds X) :=
        ⟨⟨Set.univ, isIrreducible_of_nonempty ⟨⟨x, hx⟩, trivial⟩, isClosed_univ⟩⟩
      exact (topologicalKrullDim_zero_of_discreteTopology _).trans Order.krullDim_nonneg

/-- The cited results of [GM, §2] in the trivial world (TRUE indexed `[GM, Lemma 2.3]`). -/
theorem trivialCitedSec7 : (trivialWorld p L).CitedSec7 (trivialArith p L) where
  uniform_torsion _ X _ hXc hXi _ _ _ :=
    ⟨1, 1, fun _ => X, fun _ => ⟨hXc, hXi, fun x hx => subset_closure ⟨hx, isOfFinAddOrder_of_finite x⟩⟩,
      fun _ _ => ⟨1, le_rfl, fun _ => 0, fun _ => 0, fun _ => isOfFinAddOrder_of_finite _,
        fun _ ⟨⟨x, hx, _⟩, _⟩ => Set.mem_iUnion.2 ⟨0, x, hx, rfl⟩,
        fun _ _ ⟨x, hx, _⟩ => ⟨x, hx, rfl⟩⟩⟩
  finite_torsion_small_degree _ _ _ _ _ _ := Set.toFinite _

/-- `X - p` has its only root of absolute value `p = |𝔽_p|` (Frobenius weight condition
[GM Fact 3.1] of `LocalWitness`). -/
theorem norm_root_X_sub_p (ζ : ℂ) (h : aeval ζ (X - C (p : ℤ)) = 0) :
    ‖ζ‖ = (Fintype.card (ZMod p) : ℝ) ∨ ‖ζ‖ ^ 2 = (Fintype.card (ZMod p) : ℝ) := by
  left
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h
  rw [h, ZMod.card]
  simp

/-- `F = id` on `𝒫(R_∞) = 0` is killed by every polynomial, e.g. by `X - 2` and `X - p`. -/
theorem trivialLocalModel_aeval (P : ℤ[X]) :
    aeval (show AddMonoid.End (trivialLocalModel p).FP from
      (trivialLocalModel p).frob.toAddMonoidHom) P = 0 :=
  AddMonoidHom.ext fun _ => rfl

/-! ## The local witness of Proposition 6.1 -/

/-- The formal part of the witness's local model: by `Λ_formal` it must be `FormalData.prod` of
the two factors' formal data along `pairHom`. Here both factors are `trivialFormalData` on the
zero variety, so `g = 0 + 0` and `𝒫(R_∞) = Unit × Unit`. -/
noncomputable def trivialProdFormal :
    FormalData p (ZMod p) ((trivialWorld p L).Pt ((trivialWorld p L).prod (zeroObj p L) (zeroObj p L))) :=
  (trivialFormalData p ((trivialWorld p L).Pt (zeroObj p L))).prod
    (trivialFormalData p ((trivialWorld p L).Pt (zeroObj p L)))
    ((trivialWorld p L).pairHom (zeroObj p L) (zeroObj p L))
    ((trivialWorld p L).pairHom_injective (zeroObj p L) (zeroObj p L))

/-- The local model of the witness, built from the product formal data. -/
noncomputable def trivialProdLocal :
    LocalModel p (ZMod p) ((trivialWorld p L).Pt ((trivialWorld p L).prod (zeroObj p L) (zeroObj p L))) :=
  localOfFormal p (trivialProdFormal p L) (inferInstanceAs (IsEmpty (Fin 0)))
    (inferInstanceAs (Subsingleton (Unit × Unit)))

instance : Subsingleton (trivialProdLocal p L).FP :=
  inferInstanceAs (Subsingleton (Unit × Unit))

/-- The local witness of Proposition 6.1 in the trivial world, for every `K`, `A`, `C`, `S`:
`k = 𝔽_p`, `Ω = L`, the trivial world again, `A' = C' = 0`, `ψ = 0`, `OrdRed = True`, one finite
subgroup scheme (`kerF = kerP`, rank `1 = p^(0+0)`), `Λ` the product model,
`Gk = 0` with `φ = 0` and Frobenius polynomial `X - p`, all subgroups `⊤`, residue groups `0`,
base change the identity, `X₀ = X` with `ZSp₀ = IsIrreducible`. -/
noncomputable def trivialWitness (K : Subfield L) (A C : (trivialWorld p L).Obj)
    (S : Finset ((trivialArith p L).Rat (perfSub K) ((trivialWorld p L).prod A C))) :
    SAWorld.LocalWitness (trivialWorld p L) (trivialArith p L) K A C S where
  k := ZMod p
  instField := inferInstance
  instFintype := inferInstance
  instCharP := inferInstance
  instTop := inferInstance
  instDiscrete := inferInstance
  Ω := L
  instFieldΩ := inferInstance
  instAlgClosedΩ := inferInstance
  instCharPΩ := inferInstance
  W' := trivialWorld p L
  cited' := trivialCited p L
  A' := zeroObj p L
  C' := zeroObj p L
  isConstant_C' := trivial
  ψ := 0
  ψ_injective := Function.injective_of_subsingleton _
  OrdRed := True
  ordRed := trivial
  FinSub := Unit
  rank _ := 1
  FinLe _ _ := True
  eq_of_finLe_of_rank _ _ _ _ := rfl
  kerF := ()
  kerP := ()
  kerF_le_kerP := trivial
  torusRank := 0
  abDim := 0
  rank_kerF := by simp
  rank_kerP _ := by simp
  formalA _ := trivialFormalData p ((trivialWorld p L).Pt (zeroObj p L))
  formalC := trivialFormalData p ((trivialWorld p L).Pt (zeroObj p L))
  Λ := trivialProdLocal p L
  Λ_formal := rfl
  Gk := zeroObj p L
  φ := ()
  frobenius_poly :=
    ⟨Polynomial.X - Polynomial.C (p : ℤ), monic_X_sub_C _, norm_root_X_sub_p p,
      AddMonoidHom.ext fun _ => rfl⟩
  ιF := 0
  ιF_injective := Function.injective_of_subsingleton _
  ιF_frob _ := rfl
  GkBar := ⊤
  GkR := ⊤
  torsion_mem_GkBar _ _ := AddSubgroup.mem_top _
  ιF_mem_GkR _ := AddSubgroup.mem_top _
  Rk := Unit
  instRk := inferInstance
  redk := 0
  redk_ιF _ := rfl
  redk_injOn _ _ _ _ _ := Subsingleton.elim _ _
  IntR := ⊤
  IntQ := ⊤
  PerfPts := ⊤
  IntR_le_IntQ := le_rfl
  ψ_mem_PerfPts _ := AddSubgroup.mem_top _
  mem_IntR_of_mem_S _ _ := AddSubgroup.mem_top _
  mem_IntQ_of_zsmul _ _ _ _ := AddSubgroup.mem_top _
  mem_IntR_of_mem_IntQ _ _ _ := AddSubgroup.mem_top _
  R := Unit
  instR := inferInstance
  instRFinite := inferInstance
  red := 0
  red_eq_zero_iff _ := ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩
  bc X := X
  isClosed_bc _ _ := isClosed_discrete _
  isIrreducible_bc _ _ h := h
  mem_bc_iff _ _ _ := Iff.rfl
  bc_subset_closure X _ T _ hX x hx := by
    rw [closure_discrete] at hX
    obtain ⟨t, ht, -⟩ := hX hx
    exact subset_closure ⟨t, ht, Subsingleton.elim _ _⟩
  Sub₀ := Set ((trivialWorld p L).Pt ((trivialWorld p L).prod A C))
  toL X₀ := X₀
  toΩ X₀ := X₀
  ZSp₀ X₀ := IsIrreducible X₀
  exists_sub₀ X _ := ⟨X, rfl, rfl⟩
  zSp₀_iff_L _ := ⟨fun h => trivialWorld_isZSpecial p L h, fun h => h.1⟩
  zSp₀_iff_Ω _ := ⟨fun h => trivialWorld_isZSpecial p L h, fun h => h.1⟩

/-- The cited local results of §6 hold in the trivial world (for every algebraically closed `L`
of characteristic `p`, so not only vacuously through `L = 𝔽̄_p`). -/
theorem trivialCitedLocal : (trivialWorld p L).CitedLocal (trivialArith p L) where
  local_witness K _ _ A C _ _ _ S := ⟨trivialWitness p L K A C S⟩

/-- Base change from the trivial world over `L` to itself. -/
noncomputable def trivialBaseChange : (trivialWorld p L).BaseChange (trivialWorld p L) where
  obj := id
  pt _ := 0
  pt_injective _ := Function.injective_of_subsingleton _
  continuous_pt _ := continuous_of_discreteTopology
  zSpecial_iff _ _ _ hXi :=
    ⟨fun _ => trivialWorld_isZSpecial p L (isIrreducible_of_nonempty
        ((hXi.nonempty.image _).mono subset_closure)),
      fun _ => trivialWorld_isZSpecial p L hXi⟩

theorem trivialWorld_inClass (G : (trivialWorld p L).Obj) : (trivialWorld p L).InClass G :=
  ⟨zeroObj p L, zeroObj p L, (), rfl, trivial, fun _ => ⟨(), rfl⟩, Set.toFinite _⟩

theorem trivialWorld_finiteRank (G : (trivialWorld p L).Obj) :
    FiniteRank (⊤ : AddSubgroup ((trivialWorld p L).Pt G)) :=
  (sec1_finiteRank_iff _).2 ⟨⊥, AddSubgroup.FG.bot,
    fun _ _ => ⟨1, one_ne_zero, AddSubgroup.zero_mem _⟩⟩

/-! ## The main theorems applied to the trivial model

`L = AlgebraicClosure (ZMod p)`, `G` the zero variety, `X = univ`, `Γ = G(L)`. -/

/-- `L = 𝔽̄_p`. -/
abbrev Lp : Type := AlgebraicClosure (ZMod p)

/-- `X = G(L)` for the zero variety `G` of the trivial world over `𝔽̄_p`. -/
abbrev univPt : Set ((trivialWorld p (Lp p)).Pt (zeroObj p (Lp p))) := Set.univ

theorem univPt_isIrreducible : IsIrreducible (univPt p) :=
  isIrreducible_of_nonempty Set.univ_nonempty

/-- Theorem A applies to the trivial model. -/
theorem sanity_theorem_A : (trivialWorld p (Lp p)).IsSpecial (univPt p) :=
  theorem_A (trivialWorld p (Lp p)) (trivialCited p _) (trivialArith p _)
    (trivialCitedLocal p _) (trivialCitedSec7 p _) (trivialGeomSec7 p _) (zeroObj p _)
    (trivialWorld_inClass p _ _) ⊤ (trivialWorld_finiteRank p _ _) (univPt p) isClosed_univ
    (univPt_isIrreducible p) fun x hx => subset_closure ⟨hx, AddSubgroup.mem_top x⟩

/-- Proposition 6.1 applies to the trivial model, with `K₀ = 𝔽_p` (the prime field `⊥`). -/
theorem sanity_prop_6_1 : (trivialWorld p (Lp p)).IsSpecial (univPt p) :=
  prop_6_1 (trivialWorld p (Lp p)) (trivialCited p _) (trivialArith p _)
    (trivialCitedLocal p _) (zeroObj p _) (trivialWorld_inClass p _ _) ⊥ ⟨∅, by simp⟩
    trivial ⊤ (trivialWorld_finiteRank p _ _) le_rfl (univPt p) (Set.mem_univ _)
    (univPt_isIrreducible p) fun x hx => subset_closure ⟨hx, AddSubgroup.mem_top x⟩

/-- `M = 0` has compact coordinate image (a point). -/
theorem trivialLocalModel_isCompact_bot :
    IsCompact ((trivialLocalModel p).coord '' ((⊥ : Submodule ℤ_[p] (trivialLocalModel p).FP) :
      Set (trivialLocalModel p).FP)) := by
  rw [Submodule.bot_coe, Set.image_singleton]
  exact isCompact_singleton

/-- `X(K̄) ∩ V` is dense in `X = G(L)` for `M = 0`: `V = 𝒫(R_∞) = 0` is all of `G(L)`. -/
theorem univPt_subset_closure_V :
    univPt p ⊆ closure (univPt p ∩ (trivialLocalModel p).emb ''
      (trivialLocalModel p).V (⊥ : Submodule ℤ_[p] (trivialLocalModel p).FP)) :=
  fun _ hx => subset_closure ⟨hx, (), ⟨0, Submodule.zero_mem _⟩, rfl⟩

/-- Lemma 5.2 applies to the trivial model, with the trivial local model and `M = 0`. -/
theorem sanity_lemma_5_2 : (trivialWorld p (Lp p)).IsSpecial (univPt p) :=
  lemma_5_2 (k := ZMod p) (trivialWorld p (Lp p)) (trivialCited p _) (zeroObj p _)
    (trivialLocalModel p)
    ⟨X - C 2, isGoodPoly_X_sub_two, trivialLocalModel_aeval p _⟩ ⊥ bot_le Submodule.fg_bot
    (fun _ hx => hx) (trivialLocalModel_isCompact_bot p)
    (univPt p) isClosed_univ (univPt_isIrreducible p) (univPt_subset_closure_V p)

/-- `M = 0`, as a set of formal points. -/
abbrev Mbot : Set (trivialLocalModel p).FP := ((⊥ : Submodule ℤ_[p] (trivialLocalModel p).FP) :
  Set (trivialLocalModel p).FP)

/-- Theorem B applies to the trivial local model, with `M = 0` and `X = univ`. -/
theorem sanity_theorem_B :
    ∃ A : Set (trivialLocalModel p).FP, A.Finite ∧ A ⊆ (trivialLocalModel p).V (Mbot p) ∧
      ∃ T : (trivialLocalModel p).FP → Set (trivialLocalModel p).FP,
        (∀ a ∈ A, T a ⊆ (trivialLocalModel p).V (Mbot p) ∧
          (trivialLocalModel p).frob '' T a = T a) ∧
        {x | x ∈ (trivialLocalModel p).V (Mbot p) ∧
          (trivialLocalModel p).emb x ∈ (Set.univ : Set Unit)} = ⋃ a ∈ A, (a + ·) '' T a :=
  theorem_B (trivialLocalModel p) ⊥ bot_le Submodule.fg_bot (fun _ hx => hx)
    (trivialLocalModel_isCompact_bot p) Set.univ isClosed_univ

/-- Lemma 5.1 applies to the trivial world. -/
example := lemma_5_1 (trivialWorld p (Lp p)) (trivialCited p _)

/-! ## The hypothesis bundles themselves (independent of the proofs of the main theorems)

The theorems above inherit any unfinished proofs of `theorem_A` etc. The following state only
that every hypothesis holds in the trivial model; they use no proof of a main theorem. -/

/-- All hypotheses of `theorem_A` hold together (`G = 0`, `Γ = G(L)`, `X = G(L)`). -/
theorem theorem_A_hypotheses :
    (trivialWorld p (Lp p)).Cited ∧ (trivialWorld p (Lp p)).CitedLocal (trivialArith p _) ∧
      (trivialWorld p (Lp p)).CitedSec7 (trivialArith p _) ∧ (trivialWorld p (Lp p)).GeomSec7 ∧
      (trivialWorld p (Lp p)).InClass (zeroObj p _) ∧
      FiniteRank (⊤ : AddSubgroup ((trivialWorld p (Lp p)).Pt (zeroObj p _))) ∧
      IsClosed (univPt p) ∧ IsIrreducible (univPt p) ∧
      univPt p ⊆ closure (univPt p ∩ (⊤ : AddSubgroup ((trivialWorld p (Lp p)).Pt (zeroObj p _)))) :=
  ⟨trivialCited p _, trivialCitedLocal p _, trivialCitedSec7 p _, trivialGeomSec7 p _,
    trivialWorld_inClass p _ _, trivialWorld_finiteRank p _ _, isClosed_univ,
    univPt_isIrreducible p, fun x hx => subset_closure ⟨hx, AddSubgroup.mem_top x⟩⟩

/-- All hypotheses of `lemma_5_2` hold together (trivial local model, `M = 0`, `X = G(L)`). -/
theorem lemma_5_2_hypotheses :
    (trivialWorld p (Lp p)).Cited ∧
      (∃ P : ℤ[X], IsGoodPoly P ∧ aeval (show AddMonoid.End (trivialLocalModel p).FP from
        (trivialLocalModel p).frob.toAddMonoidHom) P = 0) ∧
      (⊥ : Submodule ℤ_[p] (trivialLocalModel p).FP) ≤ (trivialLocalModel p).PR ∧
      (⊥ : Submodule ℤ_[p] (trivialLocalModel p).FP).FG ∧
      (∀ x ∈ (⊥ : Submodule ℤ_[p] (trivialLocalModel p).FP),
        (trivialLocalModel p).frob x ∈ (⊥ : Submodule ℤ_[p] (trivialLocalModel p).FP)) ∧
      IsCompact ((trivialLocalModel p).coord '' ((⊥ : Submodule ℤ_[p] (trivialLocalModel p).FP) :
        Set (trivialLocalModel p).FP)) ∧
      IsClosed (univPt p) ∧ IsIrreducible (univPt p) ∧
      univPt p ⊆ closure (univPt p ∩ (trivialLocalModel p).emb ''
        (trivialLocalModel p).V (⊥ : Submodule ℤ_[p] (trivialLocalModel p).FP)) :=
  ⟨trivialCited p _, ⟨X - C 2, isGoodPoly_X_sub_two, trivialLocalModel_aeval p _⟩, bot_le,
    Submodule.fg_bot, fun _ hx => hx, trivialLocalModel_isCompact_bot p, isClosed_univ,
    univPt_isIrreducible p, univPt_subset_closure_V p⟩

/-- Lemma 5.1 (base change) applies to the trivial model, base-changed to itself. -/
theorem sanity_lemma_5_1_baseChange :
    (trivialWorld p (Lp p)).IsSpecial (univPt p) ↔
      (trivialWorld p (Lp p)).IsSpecial
        (closure ((trivialBaseChange p (Lp p)).pt (zeroObj p _) '' univPt p)) :=
  lemma_5_1_baseChange (trivialWorld p (Lp p)) (trivialWorld p (Lp p)) (trivialCited p _)
    (trivialCited p _) (trivialBaseChange p _) (zeroObj p _) (univPt p) isClosed_univ (univPt_isIrreducible p)

/-! ## Concrete instance `p = 2` -/

example : (trivialWorld 2 (Lp 2)).IsSpecial (univPt 2) := sanity_theorem_A 2
example : (trivialWorld 2 (Lp 2)).IsSpecial (univPt 2) := sanity_prop_6_1 2
example : (trivialWorld 2 (Lp 2)).IsSpecial (univPt 2) := sanity_lemma_5_2 2

end OrdinaryML.Sanity

#print axioms OrdinaryML.Sanity.trivialFormalData
#print axioms OrdinaryML.Sanity.localOfFormal
#print axioms OrdinaryML.Sanity.trivialLocalModel
#print axioms OrdinaryML.Sanity.trivialWorld
#print axioms OrdinaryML.Sanity.trivialArith
#print axioms OrdinaryML.Sanity.trivialProdFormal
#print axioms OrdinaryML.Sanity.trivialProdLocal
#print axioms OrdinaryML.Sanity.trivialWitness
#print axioms OrdinaryML.Sanity.trivialBaseChange
#print axioms OrdinaryML.Sanity.trivialCited
#print axioms OrdinaryML.Sanity.trivialCitedLocal
#print axioms OrdinaryML.Sanity.trivialCitedSec7
#print axioms OrdinaryML.Sanity.trivialGeomSec7
#print axioms OrdinaryML.Sanity.sanity_theorem_A
#print axioms OrdinaryML.Sanity.sanity_prop_6_1
#print axioms OrdinaryML.Sanity.sanity_lemma_5_2
#print axioms OrdinaryML.Sanity.sanity_lemma_5_1_baseChange
#print axioms OrdinaryML.Sanity.sanity_theorem_B
#print axioms OrdinaryML.Sanity.theorem_A_hypotheses
#print axioms OrdinaryML.Sanity.lemma_5_2_hypotheses
