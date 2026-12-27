module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Two-sided progression counts in an interval
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

namespace Rational

def strip (C W : ℝ) (m : ℕ) (r : ℤ) : Finset ℤ :=
  (Ico ⌈C⌉ (⌈C⌉ + ⌊W⌋)).filter fun x => x ≡ r [ZMOD m]

theorem strip_range {C W : ℝ} {m : ℕ} {r x : ℤ} (h : x ∈ strip C W m r) :
    C ≤ (x : ℝ) ∧ (x : ℝ) < C + W + 1 ∧ x ≡ r [ZMOD m] := by
  obtain ⟨hh,hm⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ico.mp hh
  have hu' : (x : ℝ) < ⌈C⌉ + (⌊W⌋ : ℝ) := by exact_mod_cast hu
  exact ⟨Int.ceil_le.mp hl,by linarith [Int.ceil_lt_add_one C,Int.floor_le W],hm⟩

theorem strip_card_aux (a w m r : ℤ) (hm : 0 < m) (hw : 0 ≤ w) :
    let z : ℤ := #{x ∈ Ico a (a+w) | x ≡ r [ZMOD m]}
    w - m ≤ m*z ∧ m*z ≤ w + m := by
  dsimp
  rw [Int.Ico_filter_modEq_card a (a+w) hm r]
  let u : ℚ := ((a+w : ℤ) - (r : ℚ)) / (m : ℚ)
  let v : ℚ := ((a : ℚ) - r) / m
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  have huv : v ≤ u := div_le_div_of_nonneg_right
    (by push_cast; linarith [show 0 ≤ (w : ℚ) by exact_mod_cast hw]) hm'.le
  have hsub : u-v = (w : ℚ)/m := by
    unfold u v
    push_cast
    ring
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono huv))]
  have h₁ : (w : ℚ) - m ≤ m * ((⌈u⌉ : ℚ) - ⌈v⌉) := by
    have h : (w : ℚ)/m ≤ ((⌈u⌉ : ℚ)-⌈v⌉)+1 := by
      linarith [Int.le_ceil u,Int.ceil_lt_add_one v]
    linarith [(div_le_iff₀ hm').mp h]
  have h₂ : (m : ℚ) * ((⌈u⌉ : ℚ) - ⌈v⌉) ≤ w+m := by
    have h : (⌈u⌉ : ℚ)-⌈v⌉-1 ≤ (w : ℚ)/m := by
      linarith [Int.ceil_lt_add_one u,Int.le_ceil v]
    linarith [(le_div_iff₀ hm').mp h]
  exact_mod_cast And.intro h₁ h₂

theorem strip_card {C W : ℝ} {m : ℕ} {r : ℤ} (hm : 0 < m) (hw : 0 ≤ W) :
    W / m - 2 ≤ ((strip C W m r).card : ℝ) ∧
      ((strip C W m r).card : ℝ) ≤ W / m + 1 := by
  have hm' : 0 < (m : ℝ) := by positivity
  obtain ⟨hl,hu⟩ := strip_card_aux ⌈C⌉ ⌊W⌋ m r
    (by exact_mod_cast hm) (Int.floor_nonneg.mpr hw)
  have h₁ : (⌊W⌋ : ℝ) - m ≤ m * ((strip C W m r).card : ℝ) := by
    unfold strip
    exact_mod_cast hl
  have h₂ : (m : ℝ) * (strip C W m r).card ≤ (⌊W⌋ : ℝ) + m := by
    unfold strip
    exact_mod_cast hu
  have h₃ : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hm']
    linarith [Int.lt_floor_add_one W]
  · rw [← sub_le_iff_le_add, le_div_iff₀ hm']
    linarith [Int.floor_le W]

theorem strip_upper {C W : ℝ} {M p : ℕ} {r : ℤ} (hp : 0 < p) (hw : 0 ≤ W) (z : ZMod p) :
    (((strip C W M r).filter fun x : ℤ => (x : ZMod p) = z).card : ℝ) ≤ W / p + 1 := by
  let : NeZero p := ⟨hp.ne'⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (strip_card (C := C) (r := z.val) hp hw).2
  intro x hx
  obtain ⟨h,hz⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,(ZMod.intCast_eq_intCast_iff _ _ _).mp
    (by rw [hz,Int.cast_natCast,ZMod.natCast_zmod_val])⟩

end Rational

end BeyondBox.WeightedDiagonal
