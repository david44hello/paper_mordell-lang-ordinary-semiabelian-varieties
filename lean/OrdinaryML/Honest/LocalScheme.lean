-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.LocalDefs
public import OrdinaryML.Proofs.TheoremB
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Honest Local Scheme Bridge & Scheme-Level Theorem B (§3–§4)

Proves `formal_equations_of_closed` (§3, linear-system descent + Noetherianity + clearing
denominators), `ConstantFormalChart.toLocalModel`, and `theorem_B_honest` (§§3–4, Theorem B on
real Mathlib schemes, real multidimensional formal group laws, and `ConstantFormalChart`).
-/

@[expose] public section

open scoped PowerSeries.WithPiTopology TensorProduct

namespace OrdinaryML.Honest

section ChartAndDescent

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
variable [TopologicalSpace k] [DiscreteTopology k] {g : ℕ} {Φ : FormalGroupLaw k (Fin g)}


/-- **§3, Equations (Linear-System Descent + Noetherianity + Clearing Denominators):**
Given a `ConstantFormalChart` and any closed subvariety `X ⊆ G_Kbar(K̄)`, there exist a single
finite level `a : ℕ` and finitely many integral power series `H : Fin l → ℕ → MvPowerSeries (Fin g) k`
such that every formal point `x ∈ 𝒫(R_∞)` has an admissible level `n ≥ a` with `F^n x ∈ 𝒫(R)` at
which `H` tests `emb x ∈ X`. (Upgraded to every admissible level `n ≥ a` by
`LocalModel.equations_of_levelClosed`.) -/
theorem formal_equations_of_closed {G_Kbar : SemiabelianVariety (LocalKbar k)}
    (C : ConstantFormalChart p k Φ G_Kbar)
    (X : Set (SemiabelianVariety.RationalPoints G_Kbar)) (hX : IsClosed X) :
    ∃ (a l : ℕ) (H : Fin l → ℕ → MvPowerSeries (Fin g) k),
      ∀ x : FormalPointsInf Φ, ∃ n : ℕ, a ≤ n ∧
        (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[n] x ∈ FormalPointsInf.PR Φ ∧
        (C.emb x ∈ X ↔ ∀ r,
          evalAt (PowerSeries.X ^ (Fintype.card k ^ (n - a))) (H r)
            (FormalPointsInf.levCoord n x) = 0) := by
  classical
  obtain ⟨I, hI⟩ := C.closed_cut_out X hX
  -- Step 1: Linear-system descent to the Noetherian ring `K_∞ ⊗_R A`.
  let J : Ideal (KInf p k ⊗[PowerSeries k] C.A) :=
    { carrier := { f | ∀ x : FormalPointsInf Φ, C.emb x ∈ X → evalFormalInf (p := p) C.θ x f = 0 }
      add_mem' := fun ha hb x hx => by rw [map_add, ha x hx, hb x hx, add_zero]
      zero_mem' := fun _ _ => map_zero _
      smul_mem' := fun c f hf x hx => by rw [smul_eq_mul, map_mul, hf x hx, mul_zero] }
  have : Algebra.FiniteType (KInf p k) (KInf p k ⊗[PowerSeries k] C.A) :=
    Algebra.FiniteType.baseChange (KInf p k)
  have : IsNoetherianRing (KInf p k ⊗[PowerSeries k] C.A) :=
    Algebra.FiniteType.isNoetherianRing (KInf p k) (KInf p k ⊗[PowerSeries k] C.A)
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J : J.FG)
  -- Show `J` cuts out `X` on `𝒫(R_∞)` using a `K_∞`-basis of `K̄`!
  let B := Module.Basis.ofVectorSpace (KInf p k) (LocalKbar k)
  let proj (β : Module.Basis.ofVectorSpaceIndex (KInf p k) (LocalKbar k)) :
      (LocalKbar k ⊗[PowerSeries k] C.A) →ₗ[PowerSeries k] (KInf p k ⊗[PowerSeries k] C.A) :=
    TensorProduct.lift
      { toFun := fun c =>
          { toFun := fun a => (B.repr c β) ⊗ₜ[PowerSeries k] a
            map_add' := fun a₁ a₂ => by rw [TensorProduct.tmul_add]
            map_smul' := fun s a => by
              simp only [RingHom.id_apply, TensorProduct.tmul_smul] }
        map_add' := fun c₁ c₂ => by
          ext a; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
            Finsupp.add_apply, TensorProduct.add_tmul]
        map_smul' := fun s c => by
          ext a
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
          have hsc : s • c = (algebraMap (PowerSeries k) (KInf p k) s) • c := by
            rw [Algebra.smul_def, Algebra.smul_def]
            change algebraMap (PowerSeries k) (LocalKbar k) s * c =
              ((algebraMap (PowerSeries k) (KInf p k) s : KInf p k) : LocalKbar k) * c
            rw [algebraMap_KInf_val]
          rw [hsc, map_smul, Finsupp.smul_apply, smul_eq_mul]
          change (algebraMap (PowerSeries k) (KInf p k) s * B.repr c β) ⊗ₜ[PowerSeries k] a =
            s • (B.repr c β ⊗ₜ[PowerSeries k] a)
          rw [← Algebra.smul_def, TensorProduct.smul_tmul'] }
  have hdecomp : ∀ (f : LocalKbar k ⊗[PowerSeries k] C.A),
      ∃ F : Finset (Module.Basis.ofVectorSpaceIndex (KInf p k) (LocalKbar k)),
        (∀ β ∉ F, proj β f = 0) ∧
        ∀ x : FormalPointsInf Φ,
          evalFormal (p := p) C.θ x f =
            ∑ β ∈ F, ((evalFormalInf (p := p) C.θ x (proj β f) : KInf p k) : LocalKbar k) * B β := by
    intro f
    induction f using TensorProduct.inductionOn with
    | tmul c a =>
      refine ⟨(B.repr c).support, fun β hβ => ?_, fun x => ?_⟩
      · have h0 : B.repr c β = 0 := Finsupp.notMem_support_iff.mp hβ
        change (B.repr c β) ⊗ₜ[PowerSeries k] a = 0
        rw [h0, TensorProduct.zero_tmul]
      · have hc : c = ∑ β ∈ (B.repr c).support, ((B.repr c β : KInf p k) : LocalKbar k) * B β := by
          have hlc := B.linearCombination_repr c
          rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlc
          exact hlc.symm
        rw [evalFormal_tmul]
        conv_lhs => rw [hc]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hp : ((evalFormalInf (p := p) C.θ x (proj β (c ⊗ₜ[PowerSeries k] a)) : KInf p k) :
            LocalKbar k) = (B.repr c β : LocalKbar k) * evalFormalA (p := p) C.θ x a :=
          evalFormalInf_tmul_val (p := p) C.θ x (B.repr c β) a
        rw [hp]
        ring
    | add f₁ f₂ ih₁ ih₂ =>
      obtain ⟨F₁, h0₁, hF₁⟩ := ih₁
      obtain ⟨F₂, h0₂, hF₂⟩ := ih₂
      refine ⟨F₁ ∪ F₂, fun β hβ => ?_, fun x => ?_⟩
      · rw [Finset.mem_union, not_or] at hβ
        rw [map_add, h0₁ β hβ.1, h0₂ β hβ.2, add_zero]
      · have hs1 : ∑ β ∈ F₁ ∪ F₂,
            ((evalFormalInf (p := p) C.θ x (proj β f₁) : KInf p k) : LocalKbar k) * B β =
            ∑ β ∈ F₁, ((evalFormalInf (p := p) C.θ x (proj β f₁) : KInf p k) : LocalKbar k) * B β :=
          (Finset.sum_subset Finset.subset_union_left fun β _ hβ => by
            rw [h0₁ β hβ, map_zero]; simp).symm
        have hs2 : ∑ β ∈ F₁ ∪ F₂,
            ((evalFormalInf (p := p) C.θ x (proj β f₂) : KInf p k) : LocalKbar k) * B β =
            ∑ β ∈ F₂, ((evalFormalInf (p := p) C.θ x (proj β f₂) : KInf p k) : LocalKbar k) * B β :=
          (Finset.sum_subset Finset.subset_union_right fun β _ hβ => by
            rw [h0₂ β hβ, map_zero]; simp).symm
        rw [map_add, hF₁ x, hF₂ x, ← hs1, ← hs2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_add, map_add]
        exact (add_mul _ _ _).symm
  have hcut_S : ∀ x : FormalPointsInf Φ,
      C.emb x ∈ X ↔ ∀ f ∈ S, evalFormalInf (p := p) C.θ x f = 0 := by
    intro x
    constructor
    · intro hx f hf
      have hfJ : f ∈ J := hS ▸ Ideal.subset_span hf
      exact hfJ x hx
    · intro hS0
      have hJ0 : ∀ g ∈ J, evalFormalInf (p := p) C.θ x g = 0 := by
        intro g hg
        rw [← hS] at hg
        induction hg using Submodule.span_induction with
        | mem u hu => exact hS0 u hu
        | zero => exact map_zero _
        | add u v _ _ ihu ihv => rw [map_add, ihu, ihv, add_zero]
        | smul r u _ ihu => rw [smul_eq_mul, map_mul, ihu, mul_zero]
      rw [hI x]
      intro f hf
      obtain ⟨F, -, hF⟩ := hdecomp f
      rw [hF x]
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hprojJ : proj β f ∈ J := by
        intro y hy
        have hfy : evalFormal (p := p) C.θ y f = 0 := (hI y).mp hy f hf
        rw [hF y] at hfy
        have hlin := Fintype.linearIndependent_iff.mp (B.linearIndependent.comp
          (Subtype.val : F → _) Subtype.val_injective)
        have hsum0 : ∑ i : F, evalFormalInf (p := p) C.θ y (proj i.1 f) • B i.1 = 0 := by
          rw [← Finset.sum_attach F] at hfy
          exact hfy
        exact hlin _ hsum0 ⟨β, hβ⟩
      rw [hJ0 _ hprojJ]
      simp
  -- Step 2: Every `f ∈ S` is a finite sum `∑ c_j ⊗ a_j` (`c_j ∈ KInf p k`), so all lie in ONE level `a`.
  have hrepr : ∀ f : KInf p k ⊗[PowerSeries k] C.A,
      ∃ (m : ℕ) (cs : Fin m → KInf p k) (as : Fin m → C.A),
        f = ∑ j : Fin m, cs j ⊗ₜ[PowerSeries k] as j := by
    intro f
    induction f using TensorProduct.inductionOn with
    | tmul c a => exact ⟨1, fun _ => c, fun _ => a, by simp⟩
    | add f₁ f₂ ih₁ ih₂ =>
      obtain ⟨m₁, cs₁, as₁, rfl⟩ := ih₁
      obtain ⟨m₂, cs₂, as₂, rfl⟩ := ih₂
      refine ⟨m₁ + m₂, Fin.append cs₁ cs₂, Fin.append as₁ as₂, ?_⟩
      rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by simp [Fin.append_left, Fin.append_right]
  let l := S.card
  let gen : Fin l → KInf p k ⊗[PowerSeries k] C.A := fun r => (S.equivFin.symm r).1
  have hcut_gen : ∀ x : FormalPointsInf Φ,
      C.emb x ∈ X ↔ ∀ r : Fin l, evalFormalInf (p := p) C.θ x (gen r) = 0 := fun x => by
    rw [hcut_S x]
    constructor
    · intro h r; exact h _ (S.equivFin.symm r).2
    · intro h f hf
      have := h (S.equivFin ⟨f, hf⟩)
      simpa [gen] using this
  choose m cs as hgen using fun r : Fin l => hrepr (gen r)
  choose lvl fk hfk using fun (r : Fin l) (j : Fin (m r)) => (cs r j).2
  let a : ℕ := Finset.univ.sup fun r : Fin l => Finset.univ.sup fun j : Fin (m r) => lvl r j
  have hle_a : ∀ (r : Fin l) (j : Fin (m r)), lvl r j ≤ a := fun r j =>
    le_trans (Finset.le_sup (f := fun j => lvl r j) (Finset.mem_univ j))
      (Finset.le_sup (f := fun r => Finset.univ.sup fun j => lvl r j) (Finset.mem_univ r))
  choose fk_a hfk_a using fun (r : Fin l) (j : Fin (m r)) =>
    range_ιK_mono p k (hle_a r j) ⟨fk r j, hfk r j⟩
  choose N_rj s_rj hs_rj using fun (r : Fin l) (j : Fin (m r)) =>
    exists_clear_denom p k a (fk_a r j)
  let N : ℕ := Finset.univ.sup fun r : Fin l => Finset.univ.sup fun j : Fin (m r) => N_rj r j
  have hle_N : ∀ (r : Fin l) (j : Fin (m r)), N_rj r j ≤ N := fun r j =>
    le_trans (Finset.le_sup (f := fun j => N_rj r j) (Finset.mem_univ j))
      (Finset.le_sup (f := fun r => Finset.univ.sup fun j => N_rj r j) (Finset.mem_univ r))
  let s_clear (r : Fin l) (j : Fin (m r)) : PowerSeries k :=
    PowerSeries.X ^ (N - N_rj r j) * s_rj r j
  have hclear : ∀ (r : Fin l) (j : Fin (m r)),
      ιR p k a (PowerSeries.X ^ N) * (cs r j : LocalKbar k) = ιR p k a (s_clear r j) := by
    intro r j
    rw [← hfk_a r j]
    have hsplit : PowerSeries.X ^ N =
        PowerSeries.X ^ (N - N_rj r j) * (PowerSeries.X ^ N_rj r j : PowerSeries k) := by
      rw [← pow_add, Nat.sub_add_cancel (hle_N r j)]
    rw [hsplit, map_mul, mul_assoc, hs_rj r j, ← map_mul]
  let Fseries (r : Fin l) : MvPowerSeries (Fin (g + 1)) k :=
    ∑ j : Fin (m r),
      packRingHom (MvPowerSeries.C (s_clear r j)) *
        expandT (m := Fintype.card k ^ a) (pow_ne_zero a (Fintype.card_ne_zero (α := k)))
          (packRingHom (C.θ (as r j)))
  let H (r : Fin l) : ℕ → MvPowerSeries (Fin g) k :=
    fun i => PowerSeries.coeff i (MvPowerSeries.finSuccEquiv k g (Fseries r))
  refine ⟨a, l, H, fun x => ?_⟩
  let n₀ := (FormalPointsInf.frobInf_pow_mem_range x).choose
  have hn₀ := (FormalPointsInf.frobInf_pow_mem_range x).choose_spec
  let n := max a n₀
  have han : a ≤ n := le_max_left a n₀
  have hn := frob_iter_mem_PR (le_max_right a n₀) x hn₀
  refine ⟨n, han, hn, ?_⟩
  rw [hcut_gen x]
  refine forall_congr' fun r => ?_
  have hz := constantCoeff_levCoord n x hn
  have hu : PowerSeries.constantCoeff
      (PowerSeries.X ^ (Fintype.card k ^ (n - a)) : PowerSeries k) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
  have hsub := FormalGroupLaw.hasSubst_ps (Chart.cons_zero hu hz)
  have hval : ιR p k n (evalAt (PowerSeries.X ^ (Fintype.card k ^ (n - a))) (H r)
      (FormalPointsInf.levCoord n x)) =
      ιR p k a (PowerSeries.X ^ N) * ((evalFormalInf (p := p) C.θ x (gen r) : KInf p k) : LocalKbar k) := by
    rw [← Chart.subst_split (Fseries r) hu hz]
    simp only [Fseries]
    rw [← MvPowerSeries.substAlgHom_apply hsub, map_sum, map_sum]
    rw [hgen r, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply]
    rw [subst_packRingHom_C (s_clear r j) (pow_ne_zero (n - a) Fintype.card_ne_zero) hz]
    rw [subst_expandT (pow_ne_zero a Fintype.card_ne_zero) _ hu hz]
    have hpow_eq : (PowerSeries.X ^ (Fintype.card k ^ (n - a)) : PowerSeries k) ^ (Fintype.card k ^ a) =
        PowerSeries.X ^ (Fintype.card k ^ n) := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel han]
    rw [hpow_eq, expand_card_pow]
    have hιR_s : ιR p k n ((s_clear r j) ^ (Fintype.card k ^ (n - a))) = ιR p k a (s_clear r j) := by
      have hna : a + (n - a) = n := Nat.add_sub_of_le han
      rw [← hna]
      simpa only [Nat.add_sub_cancel_left] using ιR_add_pow_q_pow p k a (n - a) (s_clear r j)
    rw [hιR_s, ← hclear r j]
    rw [evalFormalInf_tmul_val, evalFormalA_eq_evalAtLevel (p := p) C.θ n x hn (as r j)]
    change (ιR p k a (PowerSeries.X ^ N) * (cs r j : LocalKbar k)) *
        evalAtLevel (p := p) C.θ n x hn (as r j) =
      ιR p k a (PowerSeries.X ^ N) * ((cs r j : LocalKbar k) * evalAtLevel (p := p) C.θ n x hn (as r j))
    ring
  have hXne : ιR p k a (PowerSeries.X ^ N) ≠ 0 := by
    intro h0
    have hpow0 : (PowerSeries.X ^ N : PowerSeries k) = 0 :=
      ιR_injective p k a (h0.trans (map_zero _).symm)
    exact PowerSeries.X_ne_zero (eq_zero_of_pow_eq_zero hpow0)
  constructor
  · intro h0
    apply (ιR_injective p k n)
    rw [map_zero, hval, h0]
    simp
  · intro h0
    have hmul0 : ιR p k a (PowerSeries.X ^ N) *
        ((evalFormalInf (p := p) C.θ x (gen r) : KInf p k) : LocalKbar k) = 0 := by
      rw [← hval, h0, map_zero]
    exact Subtype.ext ((mul_eq_zero.mp hmul0).resolve_left hXne)

/-- Assemble the concrete `LocalModel p k (SemiabelianVariety.RationalPoints G_Kbar)` from a
`ConstantFormalChart`. Here `ClosedInf` is `{ X | IsClosed X }` and `LevelClosed a` captures
formal trace representability at level `a` (proved for every closed `X` by
`formal_equations_of_closed`). -/
noncomputable def ConstantFormalChart.toLocalModel {G_Kbar : SemiabelianVariety (LocalKbar k)}
    (C : ConstantFormalChart p k Φ G_Kbar) :
    LocalModel p k (SemiabelianVariety.RationalPoints G_Kbar) where
  g := g
  FP := FormalPointsInf Φ
  instAddCommGroupFP := inferInstance
  instModuleFP := inferInstance
  emb := C.emb
  emb_injective := C.emb_injective
  PR := FormalPointsInf.PR Φ
  frob := FormalPointsInf.frobInf
  frob_mem := by
    rintro x ⟨z, rfl⟩
    exact ⟨FormalPointsR.frobR Φ z, rfl⟩
  exists_frob_pow_mem := FormalPointsInf.frobInf_pow_mem_range
  coord := FormalPointsInf.coord
  constantCoeff_coord := by
    rintro x ⟨z, rfl⟩ i
    rw [FormalPointsInf.coord_ofR]
    exact z.zero_const i
  coord_injOn := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [FormalPointsInf.coord_ofR, FormalPointsInf.coord_ofR] at hxy
    exact congrArg FormalPointsInf.ofR (FormalPointsR.ext fun i => congrFun hxy i)
  coord_zero := FormalPointsInf.coord_zero
  law := Φ.F
  coord_add := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_add, FormalPointsInf.coord_ofR, FormalPointsInf.coord_ofR, FormalPointsInf.coord_ofR]
    rfl
  coord_frob := by
    rintro _ ⟨x, rfl⟩
    rw [FormalPointsInf.frobInf_ofR, FormalPointsInf.coord_ofR, FormalPointsInf.coord_ofR]
    rfl
  continuous_coord_smul := continuous_coord_smul_inf (p := p)
  noetherianSpace := inferInstance
  continuous_add_left := SemiabelianVariety.continuous_add_left G_Kbar
  ClosedInf := { X | IsClosed X }
  closure_mem_closedInf _ := isClosed_closure
  LevelClosed a := { X | IsClosed X ∧
    ∃ (l : ℕ) (H : Fin l → ℕ → MvPowerSeries (Fin g) k),
      ∀ x : FormalPointsInf Φ, ∃ n : ℕ, a ≤ n ∧
        (⇑(FormalPointsInf.frobInf (Φ := Φ)))^[n] x ∈ FormalPointsInf.PR Φ ∧
        (C.emb x ∈ X ↔ ∀ r,
          evalAt (PowerSeries.X ^ (Fintype.card k ^ (n - a))) (H r)
            (FormalPointsInf.levCoord n x) = 0) }
  exists_level X hX := by
    obtain ⟨a, l, H, hH⟩ := formal_equations_of_closed C X hX
    exact ⟨a, hX, l, H, hH⟩
  levCoord := FormalPointsInf.levCoord
  levCoord_zero _ _ := rfl
  levCoord_succ := FormalPointsInf.levCoord_succ
  levCoord_frob := FormalPointsInf.levCoord_frob
  expansion _ _ hY := hY.2

/-- **THEOREM B (`thm:B`, Honest Scheme & Formal-Group Formulation):**
Let `k = 𝔽_q` of characteristic `p` with the discrete topology, `R = k[[t]]`, `K = k((t))`, `K̄ = AlgebraicClosure K`,
`Φ` a `g`-dimensional commutative formal group law over `k`, `G_Kbar` a semiabelian variety over
`K̄` equipped with a `ConstantFormalChart C` over `R`, `M ⊆ 𝒫(R)` a finitely generated
`ℤ_p`-submodule of `𝒫(R_∞)` with `F(M) ⊆ M` for coordinatewise `q`-power Frobenius, and `V = ⋃_{n ≥ 0} F^{-n} M`.
(Compactness of `coord '' M` is proved for integral `M` from `M.FG` and `continuous_coord_smul_inf`,
so it is not required as an extra hypothesis.)
Then for any Zariski-closed subvariety `X ⊆ G_Kbar(K̄)`, there exist finitely many `a_i ∈ V` and
subsets `T_i ⊆ V` with `F(T_i) = T_i` such that `X(K̄) ∩ V = ⋃_i (a_i + T_i)`.
Proved strictly from Lean's 3 standard axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem theorem_B_honest {G_Kbar : SemiabelianVariety (LocalKbar k)}
    (C : ConstantFormalChart p k Φ G_Kbar)
    (M : Submodule ℤ_[p] (FormalPointsInf Φ))
    (hMR : M ≤ FormalPointsInf.PR Φ) (hMfg : M.FG)
    (hFM : ∀ x ∈ M, FormalPointsInf.frobInf x ∈ M)
    (X : Set (SemiabelianVariety.RationalPoints G_Kbar)) (hX : IsClosed X) :
    ∃ A : Set (FormalPointsInf Φ), A.Finite ∧ A ⊆ {x | ∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ M} ∧
      ∃ T : FormalPointsInf Φ → Set (FormalPointsInf Φ),
        (∀ a ∈ A, T a ⊆ {x | ∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ M} ∧
          FormalPointsInf.frobInf '' T a = T a) ∧
        {x | (∃ n : ℕ, (⇑FormalPointsInf.frobInf)^[n] x ∈ M) ∧ C.emb x ∈ X} =
          ⋃ a ∈ A, (a + ·) '' T a :=
  OrdinaryML.theorem_B_proof_of_fg C.toLocalModel M hMR hMfg hFM X hX

end ChartAndDescent

end OrdinaryML.Honest
