module

public import BeyondBox.CurveValuation.Extend
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Algebraic closure of the residue field and transport of coefficient bounds
-/

@[expose] public section

noncomputable section

open Polynomial BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F E : Type} [Field F] [Field E]

theorem residue_closed [IsAlgClosed F] (D : Scale F) : IsAlgClosed D.Res := by
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  obtain ⟨q,hq,hd,hmon⟩ := lifts_and_degree_eq_and_monic
    (show p ∈ lifts D.red from Polynomial.map_surjective _ IsLocalRing.residue_surjective p) hm
  have hn : (q.map D.ring.subtype).degree ≠ 0 := by
    rw [degree_map_eq_of_injective D.ring.subtype_injective,hd]
    exact (degree_pos_of_irreducible hi).ne'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hn
  have ht : IsIntegral D.ring x := ⟨q,hmon,by rw [eval₂_eq_eval_map]; exact hx⟩
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  change D.ring.subtype a = x at ha
  have he : q.eval a = 0 := by
    apply D.ring.subtype_injective
    rw [map_zero,← eval₂_at_apply,← eval_map,ha]
    exact hx
  exact ⟨D.red a,by rw [← hq,eval_map,eval₂_at_apply,he,map_zero]⟩

namespace Value

variable {D : Value F} {V : Value E} {φ : F →+* E} {r : ℝ}

theorem preserve (h : ∀ x, V.v (φ x) = D.v x) {x : F} (hx : D.high x r) :
    V.high (φ x) r := by
  intro hn
  rw [h]
  exact hx ((map_ne_zero_iff _ φ.injective).mp hn)

theorem precise (h : ∀ x, V.v (φ x) = D.v x) {x : F} (hx : x ≠ 0) :
    V.scale.Exact (φ x) (D.v x) := by
  rw [← h]
  exact V.exact ((map_ne_zero_iff _ φ.injective).mpr hx)

theorem series (h : ∀ x, V.v (φ x) = D.v x) {z : PowerSeries F} (hz : Series.High D.scale z r) :
    Series.High V.scale (PowerSeries.map φ z) r := by
  intro n
  rw [PowerSeries.coeff_map]
  exact preserve h (hz n)

end Value

end BeyondBox.CurveValuation
