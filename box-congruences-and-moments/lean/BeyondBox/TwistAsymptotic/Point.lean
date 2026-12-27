module

public import BeyondBox.TwistAsymptotic.Rows
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Rational directions with the moving height cutoff
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

def positiveTwists (X : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊X⌋₊).filter Squarefree

theorem positiveTwists_mem {d : ℕ} {X : ℝ} :
    d ∈ positiveTwists X ↔ 0 < d ∧ (d : ℝ) ≤ X ∧ Squarefree d := by
  rw [positiveTwists, mem_filter, mem_Ioc]
  refine ⟨fun ⟨⟨hd, hx⟩, hs⟩ => ⟨hd, (Nat.le_floor_iff' hd.ne').mp hx, hs⟩, ?_⟩
  exact fun ⟨hd, hx, hs⟩ => ⟨⟨hd, (Nat.le_floor_iff' hd.ne').mpr hx⟩, hs⟩

/-- Projective height of a finite rational direction. -/
def naive (x : ℚ) : ℝ := max |(x.num : ℝ)| (x.den : ℝ)

def qualifies (A B : ℤ) (height : ℕ → ℚ → ℝ) (α : ℝ) (d : ℕ) (x : ℚ) : Prop :=
  (∃ y : ℚ, (d : ℚ) * y ^ 2 = cubic A B x) ∧
    0 < height d x ∧ height d x ≤ (1 / 8 + α) * Real.log d

/-- Standard facts about the canonical height on a twist, in the x-coordinate.
The last two fields encode translation invariance and the torsion criterion. -/
structure HeightData (A B : ℤ) (height : ℕ → ℚ → ℝ) (C : ℝ) : Prop where
  lower : ∀ d : ℕ, 0 < d → Squarefree d → ∀ x y : ℚ, (d : ℚ) * y ^ 2 = cubic A B x →
    Real.log (naive x) / 2 - C ≤ height d x
  nonbranch : ∀ d : ℕ, 0 < d → Squarefree d → ∀ x : ℚ, cubic A B x = 0 → height d x = 0
  translate : ∀ d : ℕ, 0 < d → Squarefree d → ∀ x y r : ℚ,
    (d : ℚ) * y ^ 2 = cubic A B x → cubic A B r = 0 → x ≠ r →
    height d (translateX A r x) = height d x
  torsion : ∀ d : ℕ, 0 < d → Squarefree d → ∀ x y r : ℚ,
    (d : ℚ) * y ^ 2 = cubic A B x → cubic A B r = 0 → x ≠ r →
    translateX A r x = x → height d x = 0

def coordinateBox (H : ℝ) : Finset ℚ :=
  (Icc (-(⌊H⌋₊ : ℤ)) (⌊H⌋₊ : ℤ) ×ˢ Ioc 0 ⌊H⌋₊).image fun p => (p.1 : ℚ) / p.2

theorem coordinateBox_mem {H : ℝ} {x : ℚ} (h : naive x ≤ H) : x ∈ coordinateBox H := by
  obtain ⟨ha, hb⟩ := max_le_iff.mp h
  have hh := (abs_nonneg _).trans ha
  have hn : x.num.natAbs ≤ ⌊H⌋₊ := (Nat.le_floor_iff hh).mpr (by simpa using ha)
  have he : |x.num| ≤ (⌊H⌋₊ : ℤ) := by simpa using (Int.ofNat_le.mpr hn)
  refine mem_image.mpr ⟨(x.num, x.den), mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp he), ?_⟩,
    Rat.num_div_den x⟩
  exact mem_Ioc.mpr ⟨x.den_pos, (Nat.le_floor_iff hh).mpr hb⟩

/-- X truncates the family of twists. Each individual height bound depends on d. -/
def pointRows (A B : ℤ) (height : ℕ → ℚ → ℝ) (C α _X : ℝ) (d : ℕ) : Finset ℚ :=
  (coordinateBox (Real.exp (2 * C) * (d : ℝ) ^ (1 / 4 + 2 * α))).filter
    (qualifies A B height α d)

variable {A B : ℤ} {height : ℕ → ℚ → ℝ} {C α X : ℝ} {d : ℕ} {x : ℚ}

theorem qualify_naive (g : HeightData A B height C) (hd : d ∈ positiveTwists X)
    (h : qualifies A B height α d x) :
    naive x ≤ Real.exp (2 * C) * (d : ℝ) ^ (1 / 4 + 2 * α) := by
  obtain ⟨hp, _, hs⟩ := positiveTwists_mem.mp hd
  obtain ⟨⟨y, hy⟩, _, hh⟩ := h
  have hpos : 0 < naive x := lt_of_lt_of_le (by exact_mod_cast x.den_pos) (le_max_right _ _)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hp
  rw [Real.rpow_def_of_pos hd', ← Real.exp_add, ← Real.log_le_iff_le_exp hpos]
  linarith [g.lower d hp hs x y hy]

theorem pointRows_mem (g : HeightData A B height C) (hd : d ∈ positiveTwists X) :
    x ∈ pointRows A B height C α X d ↔ qualifies A B height α d x := by
  rw [pointRows, mem_filter]
  exact ⟨And.right, fun h => ⟨coordinateBox_mem (qualify_naive g hd h), h⟩⟩

theorem pointRows_mono (g : HeightData A B height C) (hd : d ∈ positiveTwists X)
    {β : ℝ} (h : α ≤ β) :
    pointRows A B height C α X d ⊆ pointRows A B height C β X d := by
  intro x hx
  rw [pointRows_mem g hd] at hx ⊢
  have hd1 : 1 ≤ d := (positiveTwists_mem.mp hd).1
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  exact ⟨hx.1, hx.2.1, hx.2.2.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl h) hlog)⟩

theorem translate_point {r y : ℚ} (hr : cubic A B r = 0) (hxr : x ≠ r)
    (hy : (d : ℚ) * y ^ 2 = cubic A B x) :
    ∃ z : ℚ, (d : ℚ) * z ^ 2 = cubic A B (translateX A r x) := by
  have hn := sub_ne_zero.mpr hxr
  have he := quartic_scale A B (translateX A r x) 1 (x - r)
  have ht := root_involution hr x 1
  simp only [mul_one] at ht
  rw [translateX, mul_one, mul_div_cancel₀ _ hn, ht] at he
  have hq (t : ℚ) : quartic A B t 1 = cubic A B t := by simp [quartic, cubic]
  rw [hq, hq, ← hy] at he
  refine ⟨(3 * r ^ 2 + A) * y / (x - r) ^ 2, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 hn)
  rw [translateX, ← he]
  rw [div_pow, show ((x - r) ^ 2) ^ 2 = (x - r) ^ 4 by ring, ← mul_div_assoc,
    mul_div_cancel₀ _ (pow_ne_zero 4 hn)]
  ring

theorem pointRows_eligible (g : HeightData A B height C) {R : Finset ℚ}
    (hR : RootSet A B R) (hd : d ∈ positiveTwists X) :
    Eligible A B R (pointRows A B height C α X d) := by
  obtain ⟨hp, _, hs⟩ := positiveTwists_mem.mp hd
  intro x hx
  obtain ⟨⟨y, hy⟩, hh, hub⟩ := (pointRows_mem g hd).mp hx
  have hn : cubic A B x ≠ 0 := fun he => hh.ne' (g.nonbranch d hp hs x he)
  refine ⟨hn, ?_⟩
  intro r hr
  have hroot := (hR r).mp hr
  have hxr : x ≠ r := fun h => hn (by rw [h]; exact hroot)
  refine ⟨(pointRows_mem g hd).mpr ⟨translate_point hroot hxr hy, ?_⟩, ?_⟩
  · rw [g.translate d hp hs x y r hy hroot hxr]
    exact ⟨hh, hub⟩
  · exact fun he => hh.ne' (g.torsion d hp hs x y r hy hroot hxr he)

end BeyondBox.TwistAsymptotic
