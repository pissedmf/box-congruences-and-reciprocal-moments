module

public import BeyondBox.RankAssembly.Rates
public import Mathlib.Data.Rat.Lemmas

/-!
# Uniform slack bounds from the transported rational maps
-/

@[expose] public section

noncomputable section

open Real BeyondBox.TwistRank BeyondBox.TwistParameters BeyondBox.TwistKummer
open scoped Classical

namespace BeyondBox.RankAssembly.Packet

variable {E : Cubic} {r : ℕ} {pos : Bool} {K A : Type}
    {L : Charts E r pos K A} {c : ℝ} {s : Finset (Model E r pos)} {j : K × ℝ}
    (P : Packet L c s j)


theorem naive_divInt (a b : ℤ) (hb : b ≠ 0) :
    naive (Rat.divInt a b) ≤ max |(a:ℝ)| |(b:ℝ)| := by
  refine max_le_max ?_ ?_
  · by_cases ha : a = 0
    · simp [ha]
    have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr ha)
      (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a hb))
    simpa only [Nat.cast_natAbs, Int.cast_abs] using (Nat.cast_le (α := ℝ)).mpr hh
  · have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hb)
      (Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a b))
    rw [Int.natAbs_natCast] at hh
    simpa only [Nat.cast_natAbs, Int.cast_abs] using (Nat.cast_le (α := ℝ)).mpr hh

/-- Homogeneous numerators and denominators of the descended maps to the
short Weierstrass x-line. The common x-line height is independent of the
twist and the ordinate. The finitely many omitted parameters are harmless. -/
def RationalTests : Prop :=
  ∀ (a : P.J) (i : Fin r), ∃ U V : ℕ → ℤ, ∀ w : P.V, w ∉ P.bad →
    let d := (a.val.1.maps i).degree
    Binary.evaluate d V w.val ≠ 0 ∧
    P.point w a i = Duplication.canonical E.shortA E.shortB 1
      (Rat.divInt (Binary.evaluate d U w.val) (Binary.evaluate d V w.val)) 0

theorem rational_bound (hf : E.discriminant ≠ 0) (h : P.RationalTests)
    (a : P.J) (i : Fin r) :
    ∃ B : ℝ, ∀ w : P.V, 2 * P.point w a i ≤
      ((a.val.1.maps i).degree:ℝ) * log (Binary.H w) + B := by
  let d := (a.val.1.maps i).degree
  let err := fun w : P.V => 2 * P.point w a i - (d:ℝ) * log (Binary.H w)
  obtain ⟨K,hK⟩ := (P.bad.finite_toSet.image err).bddAbove
  obtain ⟨U,V,hV⟩ := h a i
  let T := max (Binary.cost d U) (Binary.cost d V)
  have ht : 0 < T := zero_lt_one.trans_le ((Binary.one_le_cost d U).trans (le_max_left _ _))
  obtain ⟨C,hC,hc⟩ := Duplication.uniform (E.good_short hf)
  refine ⟨max K (C/3 + log T),fun w => ?_⟩
  by_cases hb : w ∈ P.bad
  · rw [add_comm, ← sub_le_iff_le_add]
    exact (hK (show err w ∈ err '' (P.bad : Set P.V) from ⟨w,hb,rfl⟩)).trans (le_max_left _ _)
  let x := Rat.divInt (Binary.evaluate d U w.val) (Binary.evaluate d V w.val)
  have h1 : 0 < Binary.H w := zero_lt_one.trans_le (Binary.one_le_height w.property.1)
  have hn : naive x ≤ T * Binary.H w ^ d := by
    refine (naive_divInt _ _ (hV w hb).1).trans ?_
    rw [show T = max (Binary.cost d U) (Binary.cost d V) from rfl,
      max_mul_of_nonneg _ _ (pow_nonneg h1.le d)]
    exact max_le_max (Binary.bound _ _ _) (Binary.bound _ _ _)
  have hv := log_le_log (zero_lt_one.trans_le (one_le_naive x)) hn
  rw [Real.log_mul ht.ne' (pow_ne_zero _ h1.ne'), Real.log_pow] at hv
  have hz := Duplication.estimate hC (hc x)
    (Duplication.canonical_limit (E.good_short hf) 1 x 0)
  rw [Duplication.sequence_zero] at hz
  refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
  rw [(hV w hb).2]
  change 2 * Duplication.canonical E.shortA E.shortB 1 x 0 ≤
    (d:ℝ) * log (Binary.H w) + (C/3 + log T)
  linarith only [hv, (abs_le.mp hz).2]

theorem comparison (hf : E.discriminant ≠ 0) (h : P.RationalTests) (a : P.J) :
    ∃ B : ℝ, ∀ w i, 2 * P.point w a i ≤
      ((a.val.1.maps i).degree:ℝ) * log (Binary.H w) + B := by
  choose B hB using P.rational_bound hf h a
  obtain ⟨R,hR⟩ := (Set.finite_range B).bddAbove
  exact ⟨R, fun w i => (hB i w).trans (add_le_add le_rfl (hR ⟨i,rfl⟩))⟩

end BeyondBox.RankAssembly.Packet
