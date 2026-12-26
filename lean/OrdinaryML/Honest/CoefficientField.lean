-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryML.Honest.CommonSpread

/-! # Embedding the field of each spread in the local algebraic closure -/
@[expose] public section
namespace OrdinaryML.Honest
namespace FunctionRing

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [CharP L p] {K : Subfield L}
    (U : FunctionRing p K)

noncomputable def inclusion : FractionRing U.B →+* L := IsFractionRing.lift U.inj

noncomputable def coeff : Subfield L := U.inclusion.fieldRange

noncomputable def toCoeff : U.B →+* U.coeff :=
  U.inclusion.rangeRestrictField.comp (algebraMap U.B (FractionRing U.B))

noncomputable def fromCoeff : U.coeff →+* FractionRing U.B :=
  U.inclusion.rangeRestrictFieldEquiv.symm.toRingHom

omit [CharP L p] in
theorem coe_toCoeff (z : U.B) : (U.toCoeff z : L) = U.j z :=
  IsFractionRing.lift_algebraMap U.inj z

omit [CharP L p] in
theorem fromCoeff_eq (z : U.B) : U.fromCoeff (U.toCoeff z) = algebraMap _ _ z :=
  U.inclusion.rangeRestrictFieldEquiv.symm_apply_apply _

omit [CharP L p] in
theorem le_coeff : K ≤ U.coeff := fun z hz => RingHom.mem_fieldRange.mpr
  ⟨U.base ⟨z, hz⟩, U.compatible ⟨z, hz⟩⟩

omit [CharP L p] in
theorem fromCoeff_base (z : K) : U.fromCoeff (Subfield.inclusion U.le_coeff z) = U.base z := by
  apply U.inclusion.injective
  exact (U.inclusion.rangeRestrictFieldEquiv_apply_symm_apply _).trans (U.compatible z).symm

omit [CharP L p] in
theorem coeff_unit {a : U.B} (ha : IsUnit (U.j a)) : IsUnit (U.toCoeff a) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact ha.ne_zero ((U.coe_toCoeff a).symm.trans (congrArg U.coeff.subtype h))

include p in
theorem le_perfect : perfSub K ≤ perfSub U.coeff := by
  intro z hz
  obtain ⟨n, a, ha⟩ := (mem_perfectClosure_iff_pow_mem p).mp
    (show z ∈ perfectClosure K L from hz)
  exact (mem_perfectClosure_iff_pow_mem p).mpr ⟨n, ⟨a, U.le_coeff a.property⟩, ha⟩

noncomputable def perfectMap : U.B →+* perfSub U.coeff :=
  (Subfield.inclusion (show U.coeff ≤ perfSub U.coeff from fun z hz =>
    (perfectClosure U.coeff L).algebraMap_mem ⟨z, hz⟩)).comp U.toCoeff

omit [CharP L p] in
theorem perfectMap_unit {a : U.B} (ha : IsUnit (U.j a)) : IsUnit (U.perfectMap a) :=
  (U.coeff_unit ha).map (Subfield.inclusion (show U.coeff ≤ perfSub U.coeff from fun z hz =>
    (perfectClosure U.coeff L).algebraMap_mem ⟨z, hz⟩))

namespace Placement
variable {U} {P : Spread p K} {b : U.B} (S : Placement U P b) (a : Arc P)

noncomputable def intoSeries : U.B →+* PowerSeries P.k := a.ρ.comp S.map

omit [CharP L p] in
theorem invert : IsUnit (S.intoSeries a b) := S.unit.map a.ρ

noncomputable def intoLaurent : U.coeff →+* LaurentSeries P.k :=
  (P.patch.onFractions a.generic).comp (S.frac.comp U.fromCoeff)

omit [CharP L p] in
theorem on_coeff (z : U.B) :
    S.intoLaurent a (U.toCoeff z) =
      algebraMap (PowerSeries P.k) (LaurentSeries P.k) (S.intoSeries a z) := by
  rw [intoLaurent, RingHom.comp_apply, RingHom.comp_apply, U.fromCoeff_eq, S.ring]
  exact IsFractionRing.lift_algebraMap _ _

/-- The local embedding agrees with the original arc on all perfect
points of K. Uniqueness follows by taking a suitable p-power. -/
theorem localEmbedding :
    ∃ e : perfSub U.coeff →+* LocalKbar P.k,
      (∀ z : U.B, e (U.perfectMap z) = ιR p P.k 0 (S.intoSeries a z)) ∧
      (∀ x : perfSub K, e (Subfield.inclusion U.le_perfect x) = a.e x) ∧
      ∀ x, e x ∈ KInf p P.k := by
  obtain ⟨e, he, hfin⟩ := extend_perfect p U.coeff (S.intoLaurent a)
  refine ⟨e, ?_, ?_, hfin⟩
  · intro z
    exact (he (U.toCoeff z)).trans (congrArg (ιK p P.k 0) (S.on_coeff a z))
  · intro x
    obtain ⟨n, z, hz⟩ := (mem_perfectClosure_iff_pow_mem p).mp
      (show x.val ∈ perfectClosure K L from x.property)
    have hx : x ^ p ^ n = algebraMap K (perfectClosure K L) z := Subtype.ext hz.symm
    have eq : e (Subfield.inclusion U.le_perfect ((algebraMap K (perfectClosure K L) z) : perfSub K)) =
        a.e (algebraMap K (perfectClosure K L) z) := by
      refine (he (Subfield.inclusion U.le_coeff z)).trans ?_
      rw [a.extendsBase, intoLaurent, RingHom.comp_apply, RingHom.comp_apply,
        U.fromCoeff_base, S.field]
    apply (iterateFrobenius (LocalKbar P.k) p n).injective
    simp only [iterateFrobenius_def, ← map_pow, hx]
    exact eq

end Placement
end FunctionRing
end OrdinaryML.Honest
