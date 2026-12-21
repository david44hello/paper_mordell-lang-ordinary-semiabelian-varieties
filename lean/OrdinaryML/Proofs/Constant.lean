-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.World

/-!
# Constant groups: the conversion of Lemma 5.1 and complements of Lemma 7.1

* `image_constant_eq_preimage` (proof of Lemma 5.1): for `h : A' → Q` with finite
  kernel, `A'` constant: quotient by `F = ker h` (`exists_quotient`; constant by
  `isConstant_quotient_of_finite`), `h = u ∘ q` (universal property), `u` injective; image
  `U` (`exists_image`), `s : A'' → U` bijective; `exists_frobenius_factor s` gives
  `v : U → C'`; `π := v`. For constant `Y`, `q Y` is closed (`isClosedMap_of_finite_ker`) and
  constant (`constClosed_closure_image`), `Y₀ := v (s (q Y))`, and `π⁻¹ Y₀ = s (q Y)` since `v`
  is injective.
* `exists_constant_complement_torus_abelian` (proof of Lemma 7.1): identity component `S°` of
  `S` (`exists_identityComponent`), split as `T₁ + A₁` (`immersion_torus_abelian_split`),
  complements `T₂`, `A₂`; `D` = image of `T₂ × A₂` (`exists_image`), constant by
  `isConstant_of_isImmersion` and `isConstant_prod`; `S ∩ D` finite because `S° ∩ D` is and `S`
  has finitely many components.
-/

namespace OrdinaryML.SAWorld

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharP L p]

public theorem image_constant_eq_preimage (W : SAWorld p L) :
    ∀ {A' Q : W.Obj} (h : W.Hom A' Q), W.IsConstant A' → (W.hom h).ker.carrier.Finite →
      ∃ (U H₀ : W.Obj) (ι : W.Hom U Q) (π : W.Hom U H₀), W.IsImmersion ι ∧
        Set.range (W.hom ι) = Set.range (W.hom h) ∧ W.IsConstant H₀ ∧
          Function.Surjective (W.hom π) ∧
          ∀ Y ∈ W.ConstClosed A', ∃ Y₀ ∈ W.ConstClosed H₀,
            W.hom h '' Y = W.hom ι '' (W.hom π ⁻¹' Y₀) := by
  intro A' Q h hA' hfin
  have := W.t1Space A'
  -- `F = ker h` is finite, hence closed; `q : A' → A'' = A'/F`, constant.
  have hFclosed : IsClosed ((W.hom h).ker : Set (W.Pt A')) := hfin.isClosed
  obtain ⟨A'', q, hq_surj, hq_ker, hq_univ⟩ := W.exists_quotient A' (W.hom h).ker hFclosed
  have hq_fin : ((W.hom q).ker : Set (W.Pt A')).Finite := by rw [hq_ker]; exact hfin
  have hA'' : W.IsConstant A'' := W.isConstant_quotient_of_finite A' hA' q hq_surj hq_fin
    (fun H f hf => hq_univ H f (hq_ker ▸ hf))
  -- `h = u ∘ q` with `u` injective on points.
  obtain ⟨u, hu⟩ := hq_univ Q h le_rfl
  have hu_inj : Function.Injective (W.hom u) := by
    refine (injective_iff_map_eq_zero (W.hom u)).2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := hq_surj y
    have hx : x ∈ (W.hom h).ker := by rw [AddMonoidHom.mem_ker, ← hu]; exact hy
    rw [← hq_ker] at hx
    exact hx
  -- Image `U` of `u`; `s : A'' → U` is bijective on points.
  obtain ⟨U, s, ιU, hιU, hs_surj, hs⟩ := W.exists_image u
  have hs_inj : Function.Injective (W.hom s) := fun a b hab =>
    hu_inj (by rw [← hs, ← hs, hab])
  obtain ⟨C', v, hC', hsv_bij, hsv_const⟩ :=
    W.exists_frobenius_factor s hA'' ⟨hs_inj, hs_surj⟩
  have hsv : ∀ y, W.hom (W.comp s v) y = W.hom v (W.hom s y) := fun y => by
    rw [W.hom_comp]; rfl
  have hv_inj : Function.Injective (W.hom v) := by
    intro a b hab
    obtain ⟨a', rfl⟩ := hs_surj a
    obtain ⟨b', rfl⟩ := hs_surj b
    have : W.hom (W.comp s v) a' = W.hom (W.comp s v) b' := by rw [hsv, hsv, hab]
    rw [hsv_bij.1 this]
  refine ⟨U, C', ιU, v, hιU, ?_, hC', ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨y, rfl⟩ := hs_surj z
      obtain ⟨x, rfl⟩ := hq_surj y
      exact ⟨x, by rw [hs, hu]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨W.hom s (W.hom q x), by rw [hs, hu]⟩
  · intro cc
    obtain ⟨y, hy⟩ := hsv_bij.2 cc
    exact ⟨W.hom s y, by rw [← hsv, hy]⟩
  · intro Y hY
    have hqY_closed : IsClosed (W.hom q '' Y) :=
      W.isClosedMap_of_finite_ker q hq_fin Y (W.isClosed_of_constClosed A' Y hY)
    have hqY : W.hom q '' Y ∈ W.ConstClosed A'' := by
      have := W.constClosed_closure_image q hA' hA'' Y hY
      rwa [hqY_closed.closure_eq] at this
    refine ⟨W.hom (W.comp s v) '' (W.hom q '' Y), hsv_const _ hqY, ?_⟩
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨W.hom s (W.hom q x), ?_, by rw [hs, hu]⟩
      show W.hom v (W.hom s (W.hom q x)) ∈ W.hom (W.comp s v) '' (W.hom q '' Y)
      exact ⟨W.hom q x, ⟨x, hx, rfl⟩, hsv _⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, ⟨x, hx, rfl⟩, hyz⟩ := hz
      rw [hsv] at hyz
      obtain rfl := hv_inj hyz
      exact ⟨x, hx, by rw [hs, hu]⟩

public theorem exists_constant_complement_torus_abelian (W : SAWorld p L) :
    ∀ T A, W.IsTorus T → W.IsAbelian A → W.IsConstant T → W.IsConstant A →
      ∀ S : AddSubgroup (W.Pt (W.prod T A)), IsClosed (S : Set (W.Pt (W.prod T A))) →
        ∃ (D : W.Obj) (j : W.Hom D (W.prod T A)), W.IsImmersion j ∧ W.IsConstant D ∧
          (∀ c, ∃ s ∈ S, ∃ d, c = s + W.hom j d) ∧
            ((S : Set (W.Pt (W.prod T A))) ∩ Set.range (W.hom j)).Finite := by
  intro T A hT hA hTc hAc S hS
  -- Identity component `S° = range ι`, split as `T₁ + A₁`, with complements `T₂`, `A₂`.
  obtain ⟨H, ι, c, hι, hιS, hS_cov⟩ := W.exists_identityComponent (W.prod T A) S hS
  obtain ⟨T₁, A₁, i, j, hi, hj, -, -, hrange⟩ :=
    W.immersion_torus_abelian_split T A hT hA ι hι
  obtain ⟨T₂, i₂, -, -, hT_cov, hT_fin⟩ := W.exists_torus_complement T hT i hi
  obtain ⟨A₂, j₂, -, -, hA_cov, hA_fin⟩ := W.exists_abelian_complement A hA j hj
  -- `e : T₂ × A₂ → T × A`, `(t, a) ↦ (i₂ t, j₂ a)`; `D` its image, constant.
  let e : W.Hom (W.prod T₂ A₂) (W.prod T A) :=
    W.add (W.comp (W.comp W.fst i₂) W.inl) (W.comp (W.comp W.snd j₂) W.inr)
  have he : ∀ z, W.hom e z = W.hom W.inl (W.hom i₂ (W.hom W.fst z)) +
      W.hom W.inr (W.hom j₂ (W.hom W.snd z)) := by
    intro z
    simp only [e, W.hom_add, W.hom_comp, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
  obtain ⟨D, s, ιD, hιD, hs_surj, hs⟩ := W.exists_image e
  have hD : W.IsConstant D :=
    W.isConstant_of_isImmersion ιD hιD (W.isConstant_prod T A hTc hAc)
  have hrangeD : Set.range (W.hom ιD) = Set.range (W.hom e) := by
    ext w
    constructor
    · rintro ⟨d, rfl⟩
      obtain ⟨z, rfl⟩ := hs_surj d
      exact ⟨z, (hs z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨W.hom s z, hs z⟩
  refine ⟨D, ιD, hιD, hD, ?_, ?_⟩
  · -- Covering: `c = (i t₁, j a₁) + (i₂ t₂, j₂ a₂)`.
    intro cc
    obtain ⟨t₁, t₂, ht⟩ := hT_cov (W.hom W.fst cc)
    obtain ⟨a₁, a₂, ha⟩ := hA_cov (W.hom W.snd cc)
    have hs₀ : W.hom W.inl (W.hom i t₁) + W.hom W.inr (W.hom j a₁) ∈ Set.range (W.hom ι) := by
      rw [hrange]
      refine ⟨⟨t₁, ?_⟩, ⟨a₁, ?_⟩⟩
      · simp only [map_add, W.hom_fst_inl, W.hom_fst_inr, add_zero]
      · simp only [map_add, W.hom_snd_inl, W.hom_snd_inr, zero_add]
    refine ⟨_, hιS hs₀, W.hom s (W.hom W.inl t₂ + W.hom W.inr a₂), ?_⟩
    rw [hs, he]
    simp only [map_add, W.hom_fst_inl, W.hom_fst_inr, W.hom_snd_inl, W.hom_snd_inr, add_zero,
      zero_add]
    conv_lhs => rw [← W.hom_inl_add_inr cc, ht, ha]
    simp only [map_add]
    abel
  · -- Finiteness: `S° ∩ D` is finite, and `S` is a finite union of cosets of `S°`.
    have hfin0 : (Set.range (W.hom ι) ∩ Set.range (W.hom ιD)).Finite := by
      refine (Set.Finite.image2 (fun t a => W.hom W.inl t + W.hom W.inr a) hT_fin
        hA_fin).subset ?_
      rintro z ⟨hzι, hzD⟩
      rw [hrange] at hzι
      rw [hrangeD] at hzD
      obtain ⟨w, rfl⟩ := hzD
      obtain ⟨⟨t, ht⟩, ⟨a, ha⟩⟩ := hzι
      refine ⟨W.hom W.fst (W.hom e w), ⟨⟨t, ht⟩, ⟨W.hom W.fst w, ?_⟩⟩,
        W.hom W.snd (W.hom e w), ⟨⟨a, ha⟩, ⟨W.hom W.snd w, ?_⟩⟩, W.hom_inl_add_inr _⟩
      · rw [he]; simp only [map_add, W.hom_fst_inl, W.hom_fst_inr, add_zero]
      · rw [he]; simp only [map_add, W.hom_snd_inl, W.hom_snd_inr, zero_add]
    have hpiece : ∀ x, (((x + ·) '' Set.range (W.hom ι)) ∩ Set.range (W.hom ιD)).Finite := by
      intro x
      rcases (((x + ·) '' Set.range (W.hom ι)) ∩ Set.range (W.hom ιD)).eq_empty_or_nonempty
        with h0 | ⟨d₀, hd₀⟩
      · rw [h0]; exact Set.finite_empty
      · refine (hfin0.image (d₀ + ·)).subset ?_
        obtain ⟨⟨y₀, ⟨k₀, rfl⟩, rfl⟩, ⟨m₀, hm₀⟩⟩ := hd₀
        rintro d ⟨⟨y, ⟨k, rfl⟩, rfl⟩, ⟨m, hm⟩⟩
        refine ⟨W.hom ι (k - k₀), ⟨⟨k - k₀, rfl⟩, ⟨m - m₀, ?_⟩⟩, ?_⟩
        · simp only [map_sub, hm, hm₀]; abel
        · simp only [map_sub]; abel
    refine (c.finite_toSet.biUnion fun x _ => hpiece x).subset ?_
    rintro z ⟨hzS, hzD⟩
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hS_cov hzS)
    exact Set.mem_iUnion₂.2 ⟨x, Finset.mem_coe.2 hx, hzx, hzD⟩

/-- Proof of Lemma 7.1: a constant semiabelian variety receives an isogeny from a constant torus
times a constant abelian variety. Route: `φ' := φ - [q]` kills `T`, so `φ' = g ∘ α`; `A'` = image
of `g` (abelian by `isAbelian_of_surjective`, constant by `isConstant_of_isImmersion`); then
`T × A' → C`, `(t, a) ↦ t + a`, is surjective (`ψ` surjective, `ker α = T`) with finite kernel
(`finite_inter_torus_abelian`). -/
public theorem exists_isogeny_from_torus_abelian (W : SAWorld p L) :
    ∀ C, W.IsConstant C → ∃ (T A : W.Obj) (f : W.Hom (W.prod T A) C),
      W.IsTorus T ∧ W.IsAbelian A ∧ W.IsConstant T ∧ W.IsConstant A ∧
        Function.Surjective (W.hom f) ∧ (W.hom f).ker.carrier.Finite := by
  intro C hC
  obtain ⟨φ, q, T, Ab, i, α, ψ, hi, hT, hAb, hα_surj, hα_ker, hα_univ, hφi, hψα, hψ_surj, -⟩ :=
    W.exists_frobenius_torus_abelian C hC
  -- `φ' := φ - [q]` kills the torus, so it factors through `α` as `g`.
  let φ' : W.Hom C C := W.add φ (W.zsmulHom C (-(q : ℤ)))
  have hφ' : ∀ x, W.hom φ' x = W.hom φ x - (q : ℤ) • x := by
    intro x
    simp only [φ', W.hom_add, AddMonoidHom.add_apply, W.hom_zsmulHom, neg_smul, sub_eq_add_neg]
  have hker : (W.hom α).ker ≤ (W.hom φ').ker := by
    intro x hx
    have hx' : x ∈ ((W.hom α).ker : Set (W.Pt C)) := hx
    rw [hα_ker] at hx'
    obtain ⟨t, rfl⟩ := hx'
    rw [AddMonoidHom.mem_ker, hφ', hφi, sub_self]
  obtain ⟨g, hg⟩ := hα_univ C φ' hker
  -- `A'` = image of `g`: abelian and constant; `T` constant.
  obtain ⟨A', s, ιA', hιA', hs_surj, hs⟩ := W.exists_image g
  have hA' : W.IsAbelian A' := W.isAbelian_of_surjective s hAb hs_surj
  have hTc : W.IsConstant T := W.isConstant_of_isImmersion i hi hC
  have hA'c : W.IsConstant A' := W.isConstant_of_isImmersion ιA' hιA' hC
  -- `f : T × A' → C`, `(t, a) ↦ i t + ιA' a`.
  let f : W.Hom (W.prod T A') C := W.add (W.comp W.fst i) (W.comp W.snd ιA')
  have hf : ∀ z, W.hom f z = W.hom i (W.hom W.fst z) + W.hom ιA' (W.hom W.snd z) := by
    intro z
    simp only [f, W.hom_add, W.hom_comp, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
  refine ⟨T, A', f, hT, hA', hTc, hA'c, ?_, ?_⟩
  · -- Surjective: `α c = ψ (α c') = α (φ' c')`, so `c - φ' c' = i t`.
    intro c
    obtain ⟨y, hy⟩ := hψ_surj (W.hom α c)
    obtain ⟨c', rfl⟩ := hα_surj y
    have hdiff : c - W.hom φ' c' ∈ ((W.hom α).ker : Set (W.Pt C)) := by
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, hφ', map_sub, map_sub, map_zsmul, ← hψα, hy,
        sub_self]
    rw [hα_ker] at hdiff
    obtain ⟨t, ht⟩ := hdiff
    refine ⟨W.hom W.inl t + W.hom W.inr (W.hom s (W.hom α c')), ?_⟩
    rw [hf]
    simp only [map_add, W.hom_fst_inl, W.hom_fst_inr, W.hom_snd_inl, W.hom_snd_inr, add_zero,
      zero_add]
    rw [hs, hg, ht, sub_add_cancel]
  · -- Finite kernel: `z ↦ i (fst z)` is injective on `ker f`, into `range i ∩ range ιA'`.
    have hi_inj := W.injective_of_isImmersion i hi
    have hιA'_inj := W.injective_of_isImmersion ιA' hιA'
    have hkerf : ∀ z, W.hom f z = 0 →
        W.hom ιA' (W.hom W.snd z) = -W.hom i (W.hom W.fst z) := by
      intro z hz
      rw [hf] at hz
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hz
    refine Set.Finite.of_finite_image (f := fun z => W.hom i (W.hom W.fst z)) ?_ ?_
    · refine (W.finite_inter_torus_abelian i ιA' hi hιA' hT hA').subset ?_
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨_, rfl⟩, ⟨-W.hom W.snd z, ?_⟩⟩
      show W.hom ιA' (-W.hom W.snd z) = W.hom i (W.hom W.fst z)
      rw [map_neg, hkerf z hz, neg_neg]
    · intro z₁ hz₁ z₂ hz₂ h12
      have hfst : W.hom W.fst z₁ = W.hom W.fst z₂ := hi_inj h12
      have hsnd : W.hom W.snd z₁ = W.hom W.snd z₂ :=
        hιA'_inj (by rw [hkerf z₁ hz₁, hkerf z₂ hz₂, hfst])
      calc z₁ = W.hom W.inl (W.hom W.fst z₁) + W.hom W.inr (W.hom W.snd z₁) :=
            (W.hom_inl_add_inr z₁).symm
        _ = W.hom W.inl (W.hom W.fst z₂) + W.hom W.inr (W.hom W.snd z₂) := by rw [hfst, hsnd]
        _ = z₂ := W.hom_inl_add_inr z₂

end OrdinaryML.SAWorld
