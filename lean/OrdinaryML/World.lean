-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Defs
public import OrdinaryML.FormalProduct
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Irreducible
public import Mathlib.Algebra.Module.End
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.Topology.KrullDimension
public import Mathlib.Algebra.Algebra.Equiv

/-!
# The global setup (Sections 1, 5, 7)

Lean's library has group schemes over a field but no semiabelian varieties, isogenies,
quotients, `p`-rank or constant models. The global objects of the paper are therefore seen
through their groups of points: `SAWorld p L` collects the semiabelian varieties over an
algebraically closed field `L` of characteristic `p`, each through `G(L)` with its Zariski
topology, and their homomorphisms. Its fields are standard facts and cited results, each with
its source. Specialness `(1)`, isogenies, the class of Theorem A and finite rank are *defined*
here, not assumed.

Closed subvarieties of `G` are identified with the Zariski-closed subsets of `G(L)` (`L` is
algebraically closed); irreducible subvarieties with the irreducible closed subsets.
-/

@[expose] public section

open Polynomial Topology

namespace OrdinaryML

/-- A polynomial in `ℤ[T]` is *good* (§3.1, [Z, Definition 3.9]): monic, with nonzero constant
term and no complex root a root of unity. -/
def IsGoodPoly (P : ℤ[X]) : Prop :=
  P.Monic ∧ P.coeff 0 ≠ 0 ∧ ∀ ζ : ℂ, aeval ζ P = 0 → ∀ n : ℕ, 0 < n → ζ ^ n ≠ 1

/-- Semiabelian varieties over an algebraically closed field `L` of characteristic `p > 0`, seen
through their groups of `L`-points with the Zariski topology.

* `Obj`: the semiabelian varieties over `L`; `Pt G = G(L)`; `Hom G H`: homomorphisms of
  algebraic groups, acting on points by `hom`.
* `IsImmersion ι`: `ι` is the inclusion of a semiabelian subvariety (a closed immersion).
* `IsConstant G`: `G` is defined over `𝔽̄_p` (base change understood);
  `ConstClosed G`: the closed subvarieties of a constant `G` defined over `𝔽̄_p`.
* `prod A B` with projections: the product; `abDim G`, `pRank G`: dimension and `p`-rank of the
  abelian quotient of `G`. -/
structure SAWorld.{u} (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p] :
    Type (u + 1) where
  Obj : Type u
  Pt : Obj → Type
  [instAddCommGroup : ∀ G, AddCommGroup (Pt G)]
  [instTopologicalSpace : ∀ G, TopologicalSpace (Pt G)]
  Hom : Obj → Obj → Type
  hom : ∀ {G H : Obj}, Hom G H → (Pt G →+ Pt H)
  /-- [standard] Varieties: `G(L)` is a noetherian `T₁` space; semiabelian varieties are
  irreducible; translations, negation and homomorphisms are continuous. -/
  noetherianSpace : ∀ G, TopologicalSpace.NoetherianSpace (Pt G)
  t1Space : ∀ G, T1Space (Pt G)
  irreducibleSpace : ∀ G, IrreducibleSpace (Pt G)
  continuous_add_left : ∀ G (a : Pt G), Continuous (a + ·)
  continuous_neg : ∀ G, Continuous fun x : Pt G => -x
  continuous_hom : ∀ {G H} (f : Hom G H), Continuous (hom f)
  IsImmersion : ∀ {H G : Obj}, Hom H G → Prop
  /-- [standard] A semiabelian subvariety is a closed irreducible subgroup. -/
  injective_of_isImmersion : ∀ {H G} (ι : Hom H G), IsImmersion ι → Function.Injective (hom ι)
  isClosedEmbedding_of_isImmersion : ∀ {H G} (ι : Hom H G), IsImmersion ι →
    Topology.IsClosedEmbedding (hom ι)
  IsConstant : Obj → Prop
  ConstClosed : ∀ G : Obj, Set (Set (Pt G))
  /-- [standard] Constant subvarieties are closed. -/
  isClosed_of_constClosed : ∀ G (X : Set (Pt G)), X ∈ ConstClosed G → IsClosed X
  /-- [standard] The whole of a constant variety is a constant subvariety. -/
  univ_constClosed : ∀ G, IsConstant G → (Set.univ : Set (Pt G)) ∈ ConstClosed G
  /-- [standard] Composition and sums of homomorphisms. -/
  comp : ∀ {G H K : Obj}, Hom G H → Hom H K → Hom G K
  hom_comp : ∀ {G H K} (f : Hom G H) (g : Hom H K), hom (comp f g) = (hom g).comp (hom f)
  add : ∀ {G H : Obj}, Hom G H → Hom G H → Hom G H
  hom_add : ∀ {G H} (f g : Hom G H), hom (add f g) = hom f + hom g
  /-- [standard] Products `A × B` with projections and inclusions. -/
  prod : Obj → Obj → Obj
  fst : ∀ {A B : Obj}, Hom (prod A B) A
  snd : ∀ {A B : Obj}, Hom (prod A B) B
  inl : ∀ {A B : Obj}, Hom A (prod A B)
  inr : ∀ {A B : Obj}, Hom B (prod A B)
  hom_fst_inl : ∀ {A B} (x : Pt A), hom (fst (B := B)) (hom inl x) = x
  hom_snd_inl : ∀ {A B} (x : Pt A), hom (snd (B := B)) (hom inl x) = 0
  hom_fst_inr : ∀ {A B} (y : Pt B), hom (fst (A := A)) (hom inr y) = 0
  hom_snd_inr : ∀ {A B} (y : Pt B), hom (snd (A := A)) (hom inr y) = y
  hom_inl_add_inr : ∀ {A B} (z : Pt (prod A B)), hom inl (hom fst z) + hom inr (hom snd z) = z
  /-- [standard] The image of a homomorphism is a semiabelian subvariety. -/
  exists_image : ∀ {G H} (f : Hom G H), ∃ (U : Obj) (s : Hom G U) (ι : Hom U H),
    IsImmersion ι ∧ Function.Surjective (hom s) ∧ ∀ x, hom ι (hom s x) = hom f x
  /-- Dimension and `p`-rank of the abelian quotient. -/
  abDim : Obj → ℕ
  pRank : Obj → ℕ
  /-- [standard] The `p`-rank is at most the dimension. -/
  pRank_le_abDim : ∀ G, pRank G ≤ abDim G
  /-- [standard: Poincaré complete reducibility makes the abelian quotient of `G` isogenous to
  that of `Q` times a complement `K`; dimension and `p`-rank are isogeny invariant and add on
  products; `p`-rank of `K` is at most its dimension.] For a surjection `G → Q`, the dimension
  and `p`-rank of `G` are those of `Q` plus those `d, r` of a complement, with `r ≤ d`. -/
  exists_complement_ranks : ∀ {G Q} (f : Hom G Q), Function.Surjective (hom f) →
    ∃ r d : ℕ, pRank G = pRank Q + r ∧ abDim G = abDim Q + d ∧ r ≤ d
  /-- Tori and abelian varieties among the semiabelian varieties. -/
  IsTorus : Obj → Prop
  IsAbelian : Obj → Prop
  /-- [standard] Multiplication by an integer is a homomorphism. -/
  zsmulHom : ∀ (G : Obj), ℤ → Hom G G
  hom_zsmulHom : ∀ G (n : ℤ) (x : Pt G), hom (zsmulHom G n) x = n • x
  /-- [standard] A semiabelian quotient of an abelian variety is an abelian variety. -/
  isAbelian_of_surjective : ∀ {A U} (s : Hom A U), IsAbelian A → Function.Surjective (hom s) →
    IsAbelian U
  /-- [standard: the intersection of a subtorus and an abelian subvariety is affine and complete,
  hence finite] -/
  finite_inter_torus_abelian : ∀ {G T A : Obj} (i : Hom T G) (j : Hom A G), IsImmersion i →
    IsImmersion j → IsTorus T → IsAbelian A → (Set.range (hom i) ∩ Set.range (hom j)).Finite
  /-- [standard; proof of Lemma 7.1 after [PR, proof of Thm. 3.6]: take a model over `𝔽_q`
  splitting the torus `T`; the `q`-Frobenius `φ` acts as `[q]` on `T`; on the abelian quotient
  `C/T` its eigenvalues have absolute value `√q` ([GM Fact 3.1]; Weil), so `φ - [q]` induces an
  isogeny there] For constant `C`: `φ`, the torus `i : T → C`, the abelian quotient
  `α : C → C/T` (universal), and the isogeny `ψ` of `C/T` with `ψ ∘ α = α ∘ (φ - [q])`. -/
  exists_frobenius_torus_abelian : ∀ C, IsConstant C → ∃ (φ : Hom C C) (q : ℕ) (T Ab : Obj)
    (i : Hom T C) (α : Hom C Ab) (ψ : Hom Ab Ab), IsImmersion i ∧ IsTorus T ∧ IsAbelian Ab ∧
      Function.Surjective (hom α) ∧ ((hom α).ker : Set (Pt C)) = Set.range (hom i) ∧
      (∀ H (f : Hom C H), (hom α).ker ≤ (hom f).ker →
        ∃ g : Hom Ab H, ∀ x, hom g (hom α x) = hom f x) ∧
      (∀ t, hom φ (hom i t) = (q : ℤ) • hom i t) ∧
      (∀ x, hom ψ (hom α x) = hom α (hom φ x) - (q : ℤ) • hom α x) ∧
      Function.Surjective (hom ψ) ∧ (hom ψ).ker.carrier.Finite
  /-- [standard: there are no nonzero homomorphisms between tori and abelian varieties] A
  semiabelian subvariety of `T × A` (`T` a torus, `A` abelian) is the sum of a subtorus of `T` and
  an abelian subvariety of `A`. -/
  immersion_torus_abelian_split : ∀ T A, IsTorus T → IsAbelian A → ∀ {S : Obj}
    (ι : Hom S (prod T A)), IsImmersion ι → ∃ (T₁ A₁ : Obj) (i : Hom T₁ T) (j : Hom A₁ A),
      IsImmersion i ∧ IsImmersion j ∧ IsTorus T₁ ∧ IsAbelian A₁ ∧
        Set.range (hom ι) = {z | hom fst z ∈ Set.range (hom i) ∧ hom snd z ∈ Set.range (hom j)}
  /-- [standard: characters of a split torus, rational linear algebra] A subtorus has a
  complementary subtorus: `T₁ + T₂ = T` with finite intersection. -/
  exists_torus_complement : ∀ T, IsTorus T → ∀ {T₁} (i : Hom T₁ T), IsImmersion i →
    ∃ (T₂ : Obj) (i₂ : Hom T₂ T), IsImmersion i₂ ∧ IsTorus T₂ ∧
      (∀ t, ∃ t₁ t₂, t = hom i t₁ + hom i₂ t₂) ∧ (Set.range (hom i) ∩ Set.range (hom i₂)).Finite
  /-- [Milne, Abelian Varieties, Prop. 12.1 (Poincaré reducibility)] An abelian subvariety has a
  complementary abelian subvariety: `A₁ + A₂ = A` with finite intersection. -/
  exists_abelian_complement : ∀ A, IsAbelian A → ∀ {A₁} (j : Hom A₁ A), IsImmersion j →
    ∃ (A₂ : Obj) (j₂ : Hom A₂ A), IsImmersion j₂ ∧ IsAbelian A₂ ∧
      (∀ x, ∃ x₁ x₂, x = hom j x₁ + hom j₂ x₂) ∧ (Set.range (hom j) ∩ Set.range (hom j₂)).Finite
  /-- [standard] The product of a constant torus and a constant abelian variety is constant. -/
  isConstant_prod : ∀ A B, IsConstant A → IsConstant B → IsConstant (prod A B)
  /-- [standard; Z, proof of Lemma 3.3, p. 112: a connected reduced subgroup of a constant group
  is constant (its torsion is dense and all torsion is constant)] A semiabelian subvariety of a
  constant semiabelian variety is constant. -/
  isConstant_of_isImmersion : ∀ {U C} (ι : Hom U C), IsImmersion ι → IsConstant C → IsConstant U
  /-- [standard] `G(L)` is a divisible group (`L` algebraically closed). -/
  divisible : ∀ G (x : Pt G) (n : ℕ), n ≠ 0 → ∃ y, n • y = x
  /-- [standard: density of torsion in semiabelian varieties (counting `ℓ^m`-torsion, cf.
  `sec5_1_torsion_count`); each component of an algebraic subgroup contains torsion points]
  Torsion is dense in every closed subgroup. -/
  subset_closure_torsion_of_closed_subgroup : ∀ G (S : AddSubgroup (Pt G)),
    IsClosed (S : Set (Pt G)) → (S : Set (Pt G)) ⊆ closure ((S : Set (Pt G)) ∩ {x | IsOfFinAddOrder x})
  /-- [standard] A constant subvariety is the closure of its `𝔽̄_p`-points, which are torsion. -/
  subset_closure_torsion_of_constClosed : ∀ G, IsConstant G → ∀ Y ∈ ConstClosed G,
    Y ⊆ closure (Y ∩ {x | IsOfFinAddOrder x})
  /-- [standard: surjective homomorphisms are faithfully flat, hence open] -/
  isOpenMap_of_surjective : ∀ {G H} (f : Hom G H), Function.Surjective (hom f) → IsOpenMap (hom f)
  /-- [standard: a homomorphism with finite kernel is finite onto its image, hence closed] -/
  isClosedMap_of_finite_ker : ∀ {G H} (f : Hom G H), (hom f).ker.carrier.Finite →
    IsClosedMap (hom f)
  /-- [standard: a finite morphism preserves dimension, so it maps a proper closed subset of an
  irreducible variety to a proper subset of the image] -/
  image_ne_image_of_finite_ker : ∀ {G H} (f : Hom G H), (hom f).ker.carrier.Finite →
    ∀ X Z : Set (Pt G), IsClosed X → IsIrreducible X → IsClosed Z → Z ⊆ X → Z ≠ X →
      hom f '' Z ≠ hom f '' X
  /-- [standard: a product of dense sets is dense in the product variety, and addition is a
  morphism `G × G → G`] -/
  image2_add_subset_closure : ∀ G (X Y S T : Set (Pt G)), S ⊆ X → T ⊆ Y → X ⊆ closure S →
    Y ⊆ closure T → Set.image2 (· + ·) X Y ⊆ closure (Set.image2 (· + ·) S T)
  /-- [standard: a product of irreducible varieties is irreducible] -/
  isIrreducible_image2_add : ∀ G (X Y : Set (Pt G)), IsIrreducible X → IsIrreducible Y →
    IsIrreducible (Set.image2 (· + ·) X Y)
  /-- [standard] The quotient by a closed subgroup (reduced) is a semiabelian variety; the
  quotient map is surjective with that kernel and has the universal property. -/
  exists_quotient : ∀ G (B : AddSubgroup (Pt G)), IsClosed (B : Set (Pt G)) →
    ∃ (Q : Obj) (ρ : Hom G Q), Function.Surjective (hom ρ) ∧ (hom ρ).ker = B ∧
      ∀ H (f : Hom G H), B ≤ (hom f).ker → ∃ g : Hom Q H, ∀ x, hom g (hom ρ x) = hom f x
  /-- [standard] The identity component of a closed subgroup is a semiabelian subvariety of
  finite index. -/
  exists_identityComponent : ∀ G (S : AddSubgroup (Pt G)), IsClosed (S : Set (Pt G)) →
    ∃ (H : Obj) (ι : Hom H G) (c : Finset (Pt G)), IsImmersion ι ∧
      Set.range (hom ι) ⊆ S ∧ (S : Set (Pt G)) ⊆ ⋃ x ∈ c, (x + ·) '' Set.range (hom ι)
  /-- [standard: closed immersions; reduced source] A homomorphism with values in a semiabelian
  subvariety factors through it. -/
  exists_factor : ∀ {H G K : Obj} (ι : Hom H G) (f : Hom K G), IsImmersion ι →
    Set.range (hom f) ⊆ Set.range (hom ι) → ∃ g : Hom K H, ∀ x, hom ι (hom g x) = hom f x
  /-- [standard: an extension of connected groups is connected] The preimage of a semiabelian
  subvariety under a surjective homomorphism with connected kernel is irreducible. -/
  isIrreducible_preimage : ∀ {G Q U : Obj} (ρ : Hom G Q) (ι : Hom U Q), Function.Surjective (hom ρ) →
    IsIrreducible ((hom ρ).ker : Set (Pt G)) → IsImmersion ι →
      IsIrreducible (hom ρ ⁻¹' Set.range (hom ι))
  /-- [standard: a finite reduced subgroup of a constant group consists of `𝔽̄_p`-points, so the
  quotient is defined over `𝔽̄_p`; proof of Lemma 5.1] The quotient of a constant semiabelian
  variety by a finite reduced subgroup (the kernel, with the universal property) is constant. -/
  isConstant_quotient_of_finite : ∀ C, IsConstant C → ∀ {Q} (ρ : Hom C Q),
    Function.Surjective (hom ρ) → ((hom ρ).ker : Set (Pt C)).Finite →
      (∀ H (f : Hom C H), (hom ρ).ker ≤ (hom f).ker →
        ∃ g : Hom Q H, ∀ x, hom g (hom ρ x) = hom f x) → IsConstant Q
  /-- [standard: rigidity — a homomorphism between varieties defined over `𝔽̄_p` is defined over
  `𝔽̄_p`] The closure of the image of a constant subvariety under a homomorphism of constant
  varieties is constant. -/
  constClosed_closure_image : ∀ {A B} (f : Hom A B), IsConstant A → IsConstant B →
    ∀ Y ∈ ConstClosed A, closure (hom f '' Y) ∈ ConstClosed B
  /-- [standard, proof of Lemma 5.1: an isogeny bijective on points is radicial, its kernel is
  killed by a power of the relative Frobenius, which therefore factors through it; the Frobenius
  twist of a constant variety is constant and carries constant subvarieties to constant ones]
  For `u : C → U` bijective on points with `C` constant there is `v : U → C'`, `C'` constant, with
  `v ∘ u` bijective on points and carrying constant subvarieties onto constant subvarieties. -/
  exists_frobenius_factor : ∀ {C U} (u : Hom C U), IsConstant C → Function.Bijective (hom u) →
    ∃ (C' : Obj) (v : Hom U C'), IsConstant C' ∧ Function.Bijective (hom (comp u v)) ∧
      ∀ Y ∈ ConstClosed C, hom (comp u v) '' Y ∈ ConstClosed C'
  /-- The quotient `G → G/Stab_G(X)` by the scheme-theoretic translation stabilizer of a closed
  `X` [Z §3; SGA 3 VIII 6.5(e)] (its points are the translations preserving `X`). -/
  stabQuotObj : ∀ G, Set (Pt G) → Obj
  stabQuot : ∀ G (X : Set (Pt G)), Hom G (stabQuotObj G X)
  /-- [standard] The stabilizer quotient is surjective, and its kernel on points is the set of
  translations preserving `X`. -/
  stabQuot_surjective : ∀ G X, IsClosed X → Function.Surjective (hom (stabQuot G X))
  mem_ker_stabQuot : ∀ G X, IsClosed X → ∀ g, hom (stabQuot G X) g = 0 ↔ (g + ·) '' X = X
  /-- [PR §2, p. 3: "for any [`φ`-equivariant] isogeny `h : A → A'` there exists an isogeny
  `h' : A' → A` such that `h' ∘ h = n · id_A` for some positive integer `n`"] Isogeny reversal. -/
  exists_isogeny_reverse : ∀ {G H : Obj} (f : Hom G H), Function.Surjective (hom f) →
    (hom f).ker.carrier.Finite → ∃ (f' : Hom H G) (n : ℕ), 0 < n ∧
      Function.Surjective (hom f') ∧ (hom f').ker.carrier.Finite ∧ ∀ x, hom f' (hom f x) = n • x

attribute [instance] SAWorld.instAddCommGroup SAWorld.instTopologicalSpace

namespace SAWorld

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]

/-- Specialness `(1)`: `X = a + π⁻¹(X₀)` for a semiabelian subvariety `H ⊆ G` (inclusion `ι`),
a surjective homomorphism `π : H → H₀` onto a constant semiabelian variety, a constant
subvariety `X₀ ⊆ H₀` and a point `a ∈ G(L)`. -/
def IsSpecial (W : SAWorld p L) {G : W.Obj} (X : Set (W.Pt G)) : Prop :=
  ∃ (a : W.Pt G) (H H₀ : W.Obj) (ι : W.Hom H G) (π : W.Hom H H₀) (X₀ : Set (W.Pt H₀)),
    W.IsImmersion ι ∧ Function.Surjective (W.hom π) ∧ W.IsConstant H₀ ∧ X₀ ∈ W.ConstClosed H₀ ∧
      X = (a + ·) '' (W.hom ι '' (W.hom π ⁻¹' X₀))

/-- Some translate of `X` contains a Zariski-dense set of torsion points. -/
def HasDenseTorsionTranslate (W : SAWorld p L) {G : W.Obj} (X : Set (W.Pt G)) : Prop :=
  ∃ a : W.Pt G, (a + ·) '' X ⊆ closure ((a + ·) '' X ∩ {x | IsOfFinAddOrder x})

/-- An isogeny: a surjective homomorphism with finite kernel (on points). -/
def IsIsogeny (W : SAWorld p L) {G H : W.Obj} (f : W.Hom G H) : Prop :=
  Function.Surjective (W.hom f) ∧ (W.hom f).ker.carrier.Finite

/-- Ordinary (§1): the `p`-rank of the abelian quotient equals its dimension. -/
def IsOrdinary (W : SAWorld p L) (G : W.Obj) : Prop :=
  W.pRank G = W.abDim G

/-- The class of Theorem A: `G` is isogenous to a product of an ordinary semiabelian variety and
a constant one (an isogeny from the product; isogeny is symmetric up to multiplication [PR §2]). -/
def InClass (W : SAWorld p L) (G : W.Obj) : Prop :=
  ∃ (A C : W.Obj) (f : W.Hom (W.prod A C) G), W.IsOrdinary A ∧ W.IsConstant C ∧ W.IsIsogeny f

/-- `(a, c) ↦ inl a + inr c`, the points of `A × C` as pairs. -/
def pairHom (W : SAWorld p L) (A C : W.Obj) : W.Pt A × W.Pt C →+ W.Pt (W.prod A C) :=
  (W.hom W.inl).coprod (W.hom W.inr)

theorem pairHom_injective (W : SAWorld p L) (A C : W.Obj) :
    Function.Injective (W.pairHom A C) := by
  intro x y h
  have h1 := congrArg (W.hom W.fst) h
  have h2 := congrArg (W.hom W.snd) h
  simp only [pairHom, AddMonoidHom.coprod_apply, map_add, W.hom_fst_inl, W.hom_fst_inr,
    W.hom_snd_inl, W.hom_snd_inr, add_zero, zero_add] at h1 h2
  exact Prod.ext h1 h2

/-- Special in the sense of [Z, Definition 3.1]: `X` is irreducible and, with
`G → G/Stab_G(X)` the stabilizer quotient, `X/Stab_G(X) = h(Y) + a` for a homomorphism
`h : B → G/Stab_G(X)` with finite kernel from a constant `B`, a constant subvariety `Y ⊆ B` and a
point `a`. -/
def IsZSpecial (W : SAWorld p L) {G : W.Obj} (X : Set (W.Pt G)) : Prop :=
  IsIrreducible X ∧ ∃ (B : W.Obj) (Y : Set (W.Pt B)) (h : W.Hom B (W.stabQuotObj G X))
    (a : W.Pt (W.stabQuotObj G X)), W.IsConstant B ∧ Y ∈ W.ConstClosed B ∧
      (W.hom h).ker.carrier.Finite ∧ W.hom (W.stabQuot G X) '' X = (a + ·) '' (W.hom h '' Y)

/-- The cited results about specialness, each stated in its source's own terms.
[PR] Pink–Rössler, J. Algebraic Geom. 13 (2004); [Z] Ziegler, Rend. Sem. Mat. Univ. Padova
134 (2015). The bridges to the paper's `(1)` (proof of Lemma 5.1) are proved, not assumed. -/
structure Cited (W : SAWorld p L) : Prop where
  /-- [PR Thm. 3.6(b)] (positive-characteristic Manin–Mumford). Let `X` be irreducible with
  dense torsion and `B` the identity component of the reduced stabilizer (here: the image of a
  semiabelian subvariety, contained in the stabilizer with finite index), with the quotient
  `ρ : G → G/B` (surjective with kernel `B` and the universal property). Then `X/B = ā + h(X')` for a homomorphism `h : A' → G/B` with finite kernel
  from a constant `A'` and a constant subvariety `X' ⊆ A'` (defined over a finite field). -/
  manin_mumford : ∀ G (X : Set (W.Pt G)), IsClosed X → IsIrreducible X →
    X ⊆ closure (X ∩ {x | IsOfFinAddOrder x}) →
    ∀ (Hb : W.Obj) (ιB : W.Hom Hb G) (c : Finset (W.Pt G)), W.IsImmersion ιB →
      (∀ b ∈ Set.range (W.hom ιB), (b + ·) '' X = X) →
      (∀ g, (g + ·) '' X = X → g ∈ ⋃ x ∈ c, (x + ·) '' Set.range (W.hom ιB)) →
    ∀ (Q : W.Obj) (ρ : W.Hom G Q), Function.Surjective (W.hom ρ) →
      ((W.hom ρ).ker : Set (W.Pt G)) = Set.range (W.hom ιB) →
      (∀ H (f : W.Hom G H), (W.hom ρ).ker ≤ (W.hom f).ker →
        ∃ g : W.Hom Q H, ∀ x, W.hom g (W.hom ρ x) = W.hom f x) →
    ∃ (A' : W.Obj) (h : W.Hom A' Q) (X' : Set (W.Pt A')) (a : W.Pt Q), W.IsConstant A' ∧
      (W.hom h).ker.carrier.Finite ∧ X' ∈ W.ConstClosed A' ∧ W.hom ρ '' X = (a + ·) '' (W.hom h '' X')
  /-- [Z Thm. 3.10] If `F` is an endomorphism of a subgroup `S ⊆ G(L)` killed by a good
  polynomial and `T ⊆ S ∩ X` is Zariski dense in the irreducible `X` with `F(T) ⊆ T`, then `X`
  is special in the sense of [Z, Def. 3.1]. -/
  zSpecial_of_dense_invariant : ∀ G (S : AddSubgroup (W.Pt G)) (F : S →+ S) (P : ℤ[X]),
    IsGoodPoly P → aeval (show AddMonoid.End S from F) P = 0 → ∀ (X : Set (W.Pt G)), IsClosed X →
      IsIrreducible X → ∀ T : Set S, Subtype.val '' T ⊆ X → X ⊆ closure (Subtype.val '' T) →
        F '' T ⊆ T → W.IsZSpecial X

end SAWorld

/-- Finite rank (§1): `dim_ℚ (Γ ⊗_ℤ ℚ) < ∞`. -/
def FiniteRank {A : Type*} [AddCommGroup A] (Γ : AddSubgroup A) : Prop :=
  FiniteDimensional ℚ (TensorProduct ℤ ℚ Γ)

/-- A subfield finitely generated over the prime field. -/
def SubfieldFG {L : Type} [Field L] (K : Subfield L) : Prop :=
  ∃ s : Finset L, Subfield.closure (s : Set L) = K

/-- The perfect closure `K^perf = {x ∈ L | x^{p^n} ∈ K for some n}` of a subfield `K ⊆ L`. -/
noncomputable def perfSub {L : Type} [Field L] (K : Subfield L) : Subfield L :=
  (perfectClosure K L).toSubfield

namespace SAWorld

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]

/-- Fields of definition and the Galois action (§§6–7). `DefOver K G`: `G` is defined over the
subfield `K ⊆ L`; `ClosedOver K G`: closed subvarieties defined over `K`; `Rat K G = G(K)`;
`act K G σ`: the action on `G(L)` of `σ ∈ Aut(L/K)` (meaningful when `G` is defined over `K`).
All fields are standard. -/
structure Arith (W : SAWorld p L) where
  DefOver : Subfield L → W.Obj → Prop
  ClosedOver : Subfield L → ∀ G, Set (Set (W.Pt G))
  Rat : Subfield L → ∀ G, AddSubgroup (W.Pt G)
  act : ∀ (K : Subfield L) (G : W.Obj), (L ≃ₐ[K] L) → (W.Pt G ≃+ W.Pt G)
  /-- The number of coordinates of `coords K G`. -/
  chartDim : Subfield L → W.Obj → ℕ
  /-- The affine coordinates of `x`, together with the index of its chart, in a chosen chart
  containing x from a fixed finite affine open cover of G defined over K. -/
  coords : ∀ (K : Subfield L) (G : W.Obj), W.Pt G → Fin (chartDim K G) → L
  /-- `HomDefOver K f`: the homomorphism `f` is defined over `K`. -/
  HomDefOver : Subfield L → ∀ {G H : W.Obj}, W.Hom G H → Prop
  isClosed_of_closedOver : ∀ K G X, X ∈ ClosedOver K G → IsClosed X
  defOver_mono : ∀ K K' G, K ≤ K' → DefOver K G → DefOver K' G
  closedOver_mono : ∀ K K' G X, K ≤ K' → X ∈ ClosedOver K G → X ∈ ClosedOver K' G
  rat_mono : ∀ K K' G, K ≤ K' → Rat K G ≤ Rat K' G
  /-- [standard: adjoin finitely many coefficients] Any finitely generated `K` extends to a
  finitely generated field of definition of `G`, finitely many closed sets and points. -/
  exists_fg : ∀ K, SubfieldFG K → ∀ G (Xs : Finset (Set (W.Pt G))) (xs : Finset (W.Pt G)),
    (∀ X ∈ Xs, IsClosed X) → ∃ K', K ≤ K' ∧ SubfieldFG K' ∧ DefOver K' G ∧
      (∀ X ∈ Xs, X ∈ ClosedOver K' G) ∧ ∀ x ∈ xs, x ∈ Rat K' G
  /-- [standard] `σ ↦ act σ` is an action by group automorphisms. -/
  act_mul : ∀ K G, DefOver K G → ∀ (σ τ : L ≃ₐ[K] L) x, act K G (σ * τ) x = act K G σ (act K G τ x)
  /-- [standard] `K`-rational points are fixed by `Aut(L/K)`. -/
  act_rat : ∀ K G, DefOver K G → ∀ σ, ∀ x ∈ Rat K G, act K G σ x = x
  /-- [standard] Closed subvarieties defined over `K` are stable under `Aut(L/K)`. -/
  act_closedOver : ∀ K G, DefOver K G → ∀ σ, ∀ X ∈ ClosedOver K G, act K G σ '' X = X
  /-- [standard: multiplication kernels are finite, so a point with a nonzero multiple in `G(K)` is
  algebraic over `K`; Galois theory over the perfect field `K^perf`] Such a point fixed by
  `Aut(L/K^perf)` lies in `G(K^perf)`. -/
  rat_perf_of_fixed : ∀ K G, DefOver K G → ∀ x : W.Pt G, (∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Rat K G) →
    (∀ σ : L ≃ₐ[perfSub K] L, act (perfSub K) G σ x = x) → x ∈ Rat (perfSub K) G
  /-- [standard: the charts are defined over `K`, so `σ ∈ Aut(L/K)` preserves each chart and acts
  on the coordinates] -/
  coords_act : ∀ K G, DefOver K G → ∀ (σ : L ≃ₐ[K] L) (x : W.Pt G),
    coords K G (act K G σ x) = fun i => σ (coords K G x i)
  /-- [standard: the `n`-torsion subscheme `G[n]` is finite over `K`] A torsion point has
  coordinates algebraic over `K`. -/
  isAlgebraic_coords : ∀ K G, DefOver K G → ∀ x : W.Pt G, IsOfFinAddOrder x →
    ∀ i, IsAlgebraic K (coords K G x i)
  /-- [standard: `G(𝔽_q)` is finite] Over a finite field, the points of `G(K^perf)` are torsion. -/
  isOfFinAddOrder_of_finite : ∀ K G, DefOver K G → (K : Set L).Finite →
    ∀ x ∈ Rat (perfSub K) G, IsOfFinAddOrder x
  /-- [standard: adjoin the finitely many coefficients of `G`, `H` and the morphism `f`]
  Finite-coefficient descent of a supplied homomorphism. -/
  exists_fg_hom : ∀ K, SubfieldFG K → ∀ {G H : W.Obj} (f : W.Hom G H), ∃ K', K ≤ K' ∧
    SubfieldFG K' ∧ DefOver K' G ∧ DefOver K' H ∧ HomDefOver K' f
  /-- [standard: functoriality of points] A homomorphism defined over `K` maps `G(K'')` to `H(K'')`
  for every field `K'' ⊇ K`. -/
  hom_rat : ∀ K {G H : W.Obj} (f : W.Hom G H), HomDefOver K f → ∀ K'', K ≤ K'' →
    ∀ x ∈ Rat K'' G, W.hom f x ∈ Rat K'' H
  /-- [standard: the scheme-theoretic image of a `K`-subvariety under a `K`-morphism is defined
  over `K`, and its `L`-points are the closure of the image] -/
  closure_image_closedOver : ∀ K {G H : W.Obj} (f : W.Hom G H), HomDefOver K f →
    ∀ X ∈ ClosedOver K G, closure (W.hom f '' X) ∈ ClosedOver K H

/-- `K(x)`: the field generated over `K` by the coordinates of `x` (in an affine chart over `K`). -/
noncomputable def Arith.ptField {W : SAWorld p L} (Ar : W.Arith) (K : Subfield L) (G : W.Obj)
    (x : W.Pt G) : IntermediateField K L :=
  IntermediateField.adjoin K (Set.range (Ar.coords K G x))

/-- Standard facts on dimension (Krull dimension of the Zariski space) used in §7. -/
structure GeomSec7 (W : SAWorld p L) : Prop where
  /-- [standard] Varieties have finite dimension. -/
  krullDim_lt_top : ∀ G, topologicalKrullDim (W.Pt G) < ⊤
  /-- [standard] The closure of the image of a closed set under a homomorphism has at most its
  dimension. -/
  krullDim_closure_image_le : ∀ G H (f : W.Hom G H) (X : Set (W.Pt G)), IsClosed X →
    topologicalKrullDim (closure (W.hom f '' X)) ≤ topologicalKrullDim X

/-- The cited results of [GM, §2] used in §7.1. -/
structure CitedSec7 (W : SAWorld p L) (Ar : W.Arith) : Prop where
  /-- [GM Lemma 2.3 (Scanlon) and its proof — TRUE indexed statement]: For irreducible `X`
  with trivial stabilizer, finitely generated `Γ₀` and `X ∩ Γ₀^div` dense in `X`, there exist
  finitely many irreducible closed `Y_1, ..., Y_n` with dense torsion AND a uniform integer
  multiplicity bound `b` such that, for each `a` in the division hull of `Γ₀`, the torsion in
  `X - a` is covered by at most `b` translates `ζ_j + Y_{i_j} ⊆ X - a`, each with its own
  torsion point `ζ_j`. -/
  uniform_torsion : ∀ G (X : Set (W.Pt G)) (Γ₀ : AddSubgroup (W.Pt G)), IsClosed X →
    IsIrreducible X → (∀ g : W.Pt G, (g + ·) '' X = X → g = 0) → Γ₀.FG →
    X ⊆ closure (X ∩ {a | ∃ m : ℤ, m ≠ 0 ∧ m • a ∈ Γ₀}) →
    ∃ (n b : ℕ) (Y : Fin n → Set (W.Pt G)),
      (∀ i, IsClosed (Y i) ∧ IsIrreducible (Y i) ∧ Y i ⊆ closure (Y i ∩ {x | IsOfFinAddOrder x})) ∧
      ∀ a : W.Pt G, (∃ m : ℤ, m ≠ 0 ∧ m • a ∈ Γ₀) →
        ∃ (k : ℕ) (_ : k ≤ b) (idx : Fin k → Fin n) (ζ : Fin k → W.Pt G),
          (∀ j, IsOfFinAddOrder (ζ j)) ∧
          ((· - a) '' X ∩ {x | IsOfFinAddOrder x} ⊆ ⋃ j : Fin k, (ζ j + ·) '' Y (idx j)) ∧
          ∀ j : Fin k, (ζ j + ·) '' Y (idx j) ⊆ (· - a) '' X
  /-- [GM Claim 2.5] For `G` defined over a finitely generated `K` and `d > 0`, only finitely many
  torsion points `α` have `[K^perf(α) : K^perf] < d`. -/
  finite_torsion_small_degree : ∀ K, SubfieldFG K → ∀ G, Ar.DefOver K G → ∀ d : ℕ, 0 < d →
    {α : W.Pt G | IsOfFinAddOrder α ∧
      Module.finrank (perfSub K) (Ar.ptField (perfSub K) G α) < d}.Finite

/-- §6, the local witness of Proposition 6.1: ONE model, with each standard or cited fact stated on
it. The data are `G = A × C` (`A` ordinary, `C` constant) defined over an infinite finitely
generated `K₀ = K`, and a finite list `S` of points of `G(K₀^perf)`. The application to
Proposition 6.1 (`CitedLocal.local_embedding`) is a theorem. The following
paragraphs describe the intended geometric interpretation. In this abstract
version only the point map and its specified properties are data.

* Embedding and models [paper §6, the construction as in the proof of Z Prop. 4.19: spread out
  over a finite-type `𝔽_q`-algebra and shrink to the open set where the ordinary factor has good
  ordinary reduction and the points of `S` are sections; [Scanlon, Compos. Math. 141 (2005),
  Lemma 3.1], as cited in the proof of Z 4.19, for an embedding of that algebra into `R = k[[t]]`
  (the paper: through a closed point, with Hensel lifting)]: `K₀` (enlarged finitely;
  `S` stays rational over the perfect closure) embeds into `K = k((t))`, `k` finite; `Ω = K̄` with
  its world `W'`; the base changes `A'`, `C'` and `G' = A' × C'`; the injection `ψ` on points; the
  models `𝒜/R` (an extension of an abelian scheme by a torus, good ordinary reduction: `OrdRed`)
  and `𝒞 = C_k ×_k R`.
* `(10)` on the ordinary factor. Supplied: `ker F ⊆ ker [p]` on `𝒜^` [Chai–Oort §10.24]; both
  have rank `p^(t+g)`, the first by smooth parameters [§10.23], the second by the height `t + g`
  under good ordinary reduction [§§10.6, 10.9, 10.10]; equal ranks under a closed inclusion give
  equality [standard]. Deduced (in the type of `Λ_formal`): `ker F = ker [p]`, which is complete
  slope divisibility with the single slope `1` [Z Def. 4.1, `s = r₁ = 1`]. Then [Z Prop. 4.10,
  single-slope clause: the isomorphism with the special fibre is defined over `R`; Z Prop. 4.11:
  `Spf`/`Spec` equivalence] the formal group of `𝒜` is constant (`formalA`, with the coordinates of
  §3 and the `ℤ_p`-action of [Z §5.1, p. 123]).
* The constant factor `C`, defined over the same `k`: its constant model `C_k ×_k R`
  (`formalC`) [§6, last paragraph].
* `Λ`: the local setup of §3 on `G'(Ω)`, whose formal part is the product `formalA × formalC`
  (`FormalData.prod`, proved), with the standard inputs of §3, *Equations*.
* [GM Fact 3.1] for the special fibre `𝒢_k` (semiabelian over `𝔽_q`; `Gk` is its base change to
  `Ω`) and its `q`-Frobenius `φ`; [§3] the formal points of the constant model are
  `R_∞`-points of `𝒢_k` (`ιF`, injective), on which `F` is `φ`.
* [standard] torsion of `Gk(Ω)` lies in `Gk(k̄)` (the `n`-torsion is finite over `k`); formal
  points lie in `Gk(R_∞)` and reduce to `0`; reduction `Gk(R_∞) → Gk(k)` is injective on
  `Gk(R_∞) ∩ Gk(k̄) = Gk(k)` (`k` is algebraically closed in `R_∞`).
* Integral points: `IntR = 𝒢(R_∞)` contains `ψ(S)` [construction]; `ψ` lands in `G'(K^perf)`;
  `IntQ = 𝒢(Q)`, `Q` the valuation ring of `Ω`, is closed under division [Z Lemma 4.18];
  `𝒢(Q) ∩ G'(K^perf) ⊆ 𝒢(R_∞)` (`Q ∩ K^perf = R_∞`); reduction `IntR → 𝒢_k(k)` (finite: residue
  field `k`) vanishes on an integral point exactly when that point lies in
  the image of the formal embedding [§3].
* Base change `bc X = X_Ω` of `K₀`-closed sets [standard]: closedness, geometric irreducibility,
  rational points, density (expansion of coefficients in a field basis). Specialness in the sense
  of [Z, Def. 3.1]: `X` and `bc X` are the base changes to `L` and to `Ω` of one `X₀` over the
  algebraic closure `K̄₀` of `K₀`, and [Z Lemma 3.4] applies to `K̄₀ ⊆ L` and to `K̄₀ ⊆ Ω`. -/
structure LocalWitness.{u} (W : SAWorld.{u} p L) (Ar : W.Arith) (K : Subfield L) (A C : W.Obj)
    (S : Finset (Ar.Rat (perfSub K) (W.prod A C))) : Type (u + 1) where
  k : Type
  [instField : Field k]
  [instFintype : Fintype k]
  [instCharP : CharP k p]
  [instTop : TopologicalSpace k]
  [instDiscrete : DiscreteTopology k]
  Ω : Type
  [instFieldΩ : Field Ω]
  [instAlgClosedΩ : IsAlgClosed Ω]
  [instCharPΩ : CharP Ω p]
  W' : SAWorld.{u} p Ω
  /-- [PR Thm. 3.6(b), Z Thm. 3.10] over `Ω`. -/
  cited' : W'.Cited
  A' : W'.Obj
  C' : W'.Obj
  isConstant_C' : W'.IsConstant C'
  ψ : Ar.Rat (perfSub K) (W.prod A C) →+ W'.Pt (W'.prod A' C')
  ψ_injective : Function.Injective ψ
  /-- `𝒜` has good ordinary reduction: its special fibre is an extension of an ordinary abelian
  variety by a torus. -/
  OrdRed : Prop
  /-- [construction] -/
  ordRed : OrdRed
  /-- Finite locally free subgroup schemes of the formal `p`-divisible group `𝒜^` over `R`
  (through [Z Prop. 4.11], of the `p`-divisible group over `Spec R`), with their ranks and closed
  inclusions. -/
  FinSub : Type
  rank : FinSub → ℕ
  FinLe : FinSub → FinSub → Prop
  /-- [standard: over the local ring `R`, a closed immersion of finite locally free `R`-schemes of
  the same rank is an isomorphism] -/
  eq_of_finLe_of_rank : ∀ H₁ H₂, FinLe H₁ H₂ → rank H₁ = rank H₂ → H₁ = H₂
  /-- `ker (F : 𝒜^ → 𝒜^⁽ᵖ⁾)` and `ker [p]` on `𝒜^`. -/
  kerF : FinSub
  kerP : FinSub
  /-- [Chai–Oort §10.24, p. 531: `[p] = V ∘ F`] -/
  kerF_le_kerP : FinLe kerF kerP
  /-- The torus rank `t` and the abelian dimension `g` of `𝒜`. -/
  torusRank : ℕ
  abDim : ℕ
  /-- [Chai–Oort §10.23, pp. 530–531: in smooth parameters, `ker F` is cut out by the `p`-th
  powers of the `t + g` coordinates] -/
  rank_kerF : rank kerF = p ^ (torusRank + abDim)
  /-- [height of `𝒜^`: the torus contributes `t`; the formal part of an ordinary abelian variety of
  dimension `g` has height `g` (Chai–Oort §10.9 (4)–(5), §10.10 (1), (4), (5), p. 526); the rank
  of the first torsion is locally constant (Chai–Oort §10.6, p. 524, for `n = 1`)] -/
  rank_kerP : OrdRed → rank kerP = p ^ (torusRank + abDim)
  /-- [Z Def. 4.1 with `s = r₁ = 1`: `ker [p] = ker F` is complete slope divisibility with the
  single slope `1`; Z Prop. 4.10, single-slope clause (the isomorphism `𝒜^ ≅ (𝒜^_k)_R` is defined
  over `R` itself); Z Prop. 4.11 (`Spf`/`Spec`); §3 coordinates; Z §5.1 p. 123 for the
  `ℤ_p`-action] -/
  formalA : kerF = kerP → FormalData p k (W'.Pt A')
  /-- [§6, last paragraph: `C` is defined over `k`, with the constant model `C_k ×_k R`; no
  ordinarity condition] -/
  formalC : FormalData p k (W'.Pt C')
  Λ : LocalModel p k (W'.Pt (W'.prod A' C'))
  /-- Input identifying the formal part of `Λ` with the constructed product (`FormalData.prod`). -/
  Λ_formal : Λ.toFormalData =
    (formalA (eq_of_finLe_of_rank kerF kerP kerF_le_kerP
      (rank_kerF.trans (rank_kerP ordRed).symm))).prod
      formalC (W'.pairHom A' C') (W'.pairHom_injective A' C')
  Gk : W'.Obj
  φ : W'.Hom Gk Gk
  /-- [GM Fact 3.1] -/
  frobenius_poly : ∃ P : ℤ[X], P.Monic ∧
    (∀ ζ : ℂ, aeval ζ P = 0 → ‖ζ‖ = (Fintype.card k : ℝ) ∨ ‖ζ‖ ^ 2 = (Fintype.card k : ℝ)) ∧
    aeval (show AddMonoid.End (W'.Pt Gk) from W'.hom φ) P = 0
  ιF : Λ.FP →+ W'.Pt Gk
  ιF_injective : Function.Injective ιF
  ιF_frob : ∀ x, ιF (Λ.frob x) = W'.hom φ (ιF x)
  /-- `Gk(k̄)`. -/
  GkBar : AddSubgroup (W'.Pt Gk)
  /-- `Gk(R_∞)` (`R_∞ ⊆ Ω`). -/
  GkR : AddSubgroup (W'.Pt Gk)
  /-- [standard: the `n`-torsion of the semiabelian `𝒢_k` is finite over `k`, so its points are
  `k̄`-points] -/
  torsion_mem_GkBar : ∀ y : W'.Pt Gk, IsOfFinAddOrder y → y ∈ GkBar
  /-- [§3] Formal points of the constant model are `R_∞`-points. -/
  ιF_mem_GkR : ∀ x, ιF x ∈ GkR
  /-- Reduction `Gk(R_∞) → Gk(k)`; `Rk = Gk(k)`. -/
  Rk : Type
  [instRk : AddCommGroup Rk]
  redk : GkR →+ Rk
  /-- [§3] Formal points reduce to the identity. -/
  redk_ιF : ∀ x, redk ⟨ιF x, ιF_mem_GkR x⟩ = 0
  /-- [standard: `k̄ ∩ R_∞ = k`, and reduction is injective on `Gk(k)`] Reduction is injective on
  the integral constant points. -/
  redk_injOn : Set.InjOn redk {y | (y : W'.Pt Gk) ∈ GkBar}
  /-- `IntR = 𝒢(R_∞)` and `IntQ = 𝒢(Q)`, `Q` the valuation ring of `Ω`, inside `G'(Ω)`;
  `PerfPts = G'(K^perf)`, `K^perf = K_∞`. -/
  IntR : AddSubgroup (W'.Pt (W'.prod A' C'))
  IntQ : AddSubgroup (W'.Pt (W'.prod A' C'))
  PerfPts : AddSubgroup (W'.Pt (W'.prod A' C'))
  /-- [`R_∞ ⊆ Q`] -/
  IntR_le_IntQ : IntR ≤ IntQ
  /-- [`K₀^perf ⊆ K^perf`] The chosen point map lands in the perfect local points. -/
  ψ_mem_PerfPts : ∀ x, ψ x ∈ PerfPts
  /-- [construction] -/
  mem_IntR_of_mem_S : ∀ s ∈ S, ψ s ∈ IntR
  /-- [Z Lemma 4.18, p. 122, for `𝒢 ⊗ Q`, an extension of an abelian scheme by a torus over `Q`]
  If a nonzero multiple of `a ∈ G'(Ω)` lies in `𝒢(Q)`, so does `a`. -/
  mem_IntQ_of_zsmul : ∀ (a : W'.Pt (W'.prod A' C')) (n : ℤ), n ≠ 0 → n • a ∈ IntQ → a ∈ IntQ
  /-- [standard: `Q ∩ K^perf = R_∞`, so `𝒢(Q) ∩ G'(K^perf) = 𝒢(R_∞)`] -/
  mem_IntR_of_mem_IntQ : ∀ y ∈ PerfPts, y ∈ IntQ → y ∈ IntR
  R : Type
  [instR : AddCommGroup R]
  [instRFinite : Finite R]
  red : IntR →+ R
  red_eq_zero_iff : ∀ y : IntR, red y = 0 ↔ (y : W'.Pt (W'.prod A' C')) ∈ Set.range Λ.emb
  bc : Set (W.Pt (W.prod A C)) → Set (W'.Pt (W'.prod A' C'))
  isClosed_bc : ∀ X ∈ Ar.ClosedOver K (W.prod A C), IsClosed (bc X)
  isIrreducible_bc : ∀ X ∈ Ar.ClosedOver K (W.prod A C), IsIrreducible X → IsIrreducible (bc X)
  mem_bc_iff : ∀ X ∈ Ar.ClosedOver K (W.prod A C), ∀ x, ψ x ∈ bc X ↔ (x : W.Pt (W.prod A C)) ∈ X
  bc_subset_closure : ∀ X ∈ Ar.ClosedOver K (W.prod A C),
    ∀ T : Set (Ar.Rat (perfSub K) (W.prod A C)), Subtype.val '' T ⊆ X →
      X ⊆ closure (Subtype.val '' T) → bc X ⊆ closure (ψ '' T)
  /-- The closed subvarieties of `G₀ = (A × C)_{K̄₀}`, `K̄₀` the algebraic closure of `K₀` in `L`
  (embedded also in `Ω`): the common object of the two base changes. -/
  Sub₀ : Type
  /-- `X₀ ↦ X₀(L)`, the base change to `L ⊇ K̄₀`. -/
  toL : Sub₀ → Set (W.Pt (W.prod A C))
  /-- `X₀ ↦ X₀(Ω)`, the base change to `Ω ⊇ K̄₀`. -/
  toΩ : Sub₀ → Set (W'.Pt (W'.prod A' C'))
  /-- Specialness of `X₀ ⊆ G₀` in the sense of [Z, Def. 3.1]. -/
  ZSp₀ : Sub₀ → Prop
  /-- [standard] A closed set defined over `K₀` is the base change to `L` of one over `K̄₀`, whose
  base change to `Ω` is `bc X`. -/
  exists_sub₀ : ∀ X ∈ Ar.ClosedOver K (W.prod A C), ∃ X₀, toL X₀ = X ∧ toΩ X₀ = bc X
  /-- [Z Lemma 3.4, `K̄₀ ⊆ L`] -/
  zSp₀_iff_L : ∀ X₀, ZSp₀ X₀ ↔ W.IsZSpecial (toL X₀)
  /-- [Z Lemma 3.4, `K̄₀ ⊆ Ω`] -/
  zSp₀_iff_Ω : ∀ X₀, ZSp₀ X₀ ↔ W'.IsZSpecial (toΩ X₀)

/-- The cited local results of §6: the data of Proposition 6.1 have a local witness. -/
structure CitedLocal (W : SAWorld p L) (Ar : W.Arith) : Prop where
  local_witness : ∀ K, SubfieldFG K → (K : Set L).Infinite → ∀ (A C : W.Obj), W.IsOrdinary A →
    W.IsConstant C → Ar.DefOver K (W.prod A C) →
    ∀ S : Finset (Ar.Rat (perfSub K) (W.prod A C)), Nonempty (LocalWitness W Ar K A C S)

/-- An injective continuous point map modeling base change to an
algebraically closed extension, with the stated specialness comparison. -/
structure BaseChange {L' : Type} [Field L'] [IsAlgClosed L'] [CharP L' p] (W : SAWorld p L)
    (W' : SAWorld p L') where
  obj : W.Obj → W'.Obj
  pt : ∀ G, W.Pt G →+ W'.Pt (obj G)
  pt_injective : ∀ G, Function.Injective (pt G)
  /-- [standard] -/
  continuous_pt : ∀ G, Continuous (pt G)
  /-- [Z Lemma 3.4] `X` is special iff `X_{L'}` is (in the sense of [Z, Def. 3.1]). -/
  zSpecial_iff : ∀ G (X : Set (W.Pt G)), IsClosed X → IsIrreducible X →
    (W.IsZSpecial X ↔ W'.IsZSpecial (closure (pt G '' X)))

end SAWorld

end OrdinaryML
