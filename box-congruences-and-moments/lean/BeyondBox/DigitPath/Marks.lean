module

public import BeyondBox.DigitPath.Fraction
public import BeyondBox.DigitPath.Integer
public import BeyondBox.DigitPath.ThirtyTwo
public import BeyondBox.DigitPath.Ticket

/-!
# Finite integer lists and exact rational tests for signed dilates
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


open BeyondBox.ApproxPath

abbrev Bad := ℕ → Finset ℕ

/-- Suppress a list if it exceeds the uniform cap. This test uses integer powers. -/
def capped (bad : Bad) (q : ℕ) :=
  if (bad q).card ^ 100 ≤ q ^ 81 then bad q else ∅

theorem cap_iff (bad : Bad) (q : ℕ) :
    (bad q).card ^ 100 ≤ q ^ 81 ↔ ((bad q).card:ℝ) ≤ (q:ℝ)^(0.81:ℝ) := by
  exact root_cmp q 81 100 (by norm_num) (by norm_num) _

theorem capped_bound (bad : Bad) (q : ℕ) :
    ((capped bad q).card:ℝ) ≤ (q:ℝ)^(0.81:ℝ) := by
  unfold capped
  split
  · exact (cap_iff _ _).mp ‹_›
  simp only [card_empty,Nat.cast_zero]
  positivity

theorem capped_eventually {bad : Bad}
    (h : ∀ᶠ q : ℕ in atTop, ((bad q).card:ℝ) ≤ (q:ℝ)^(0.805:ℝ)) :
    ∀ᶠ q : ℕ in atTop, capped bad q = bad q := by
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with q hq hp
  unfold capped
  exact ite_eq_left ((cap_iff _ _).mpr (hq.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by norm_num))))

abbrev Label := ℤ × ℕ × ℤ

def marks (bad : Bad) (q : ℕ) : Finset Label :=
  signs ×ˢ (capped bad q ×ˢ Icc (-5:ℤ) 5)

def centre (q : ℕ) (i : Label) : ℚ :=
  ((i.2.1:ℚ)/q + i.2.2) / i.1

def test32 (bad : Bad) (q : ℕ) : Ticket where
  depth := q
  test := fun r => decide (∃ i ∈ marks bad q, |r - centre q i| ≤ 2 / (q:ℚ)^2)

theorem marks_bound (bad : Bad) (q : ℕ) :
    ((marks bad q).card:ℝ) ≤ 66 * (q:ℝ)^(0.81:ℝ) := by
  have hs : signs.card = 6 := by decide
  have hi : (Icc (-5:ℤ) 5).card = 11 := by decide
  rw [marks,card_product,card_product,hs,hi]
  push_cast
  linarith [capped_bound bad q]

theorem hit32_iff (bad : Bad) (q : ℕ) (f : ℕ → ℕ) :
    Hit f (test32 bad q) ↔
      ∃ i ∈ marks bad q, |(rat f q:ℝ) - (centre q i:ℝ)| ≤ 2/(q:ℝ)^2 := by
  unfold Hit test32
  rw [decide_eq_true_eq]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [← Rat.cast_sub,← Rat.cast_abs,
    show 2/(q:ℝ)^2 = ((2/(q:ℚ)^2:ℚ):ℝ) by push_cast; rfl,Rat.cast_le]

theorem cover32 (bad : Bad) (q : ℕ) (hq : 0 < q)
    (f : ℕ → ℕ) (h : law32.Valid f) (hit : Hit f (test32 bad q)) :
    ∃ i ∈ marks bad q, |value f - (centre q i:ℝ)| ≤ 3/(q:ℝ)^2 := by
  obtain ⟨i,hi,he⟩ := (hit32_iff _ _ _).mp hit
  have hu : |value f - (rat f q:ℝ)| ≤ 1/(q:ℝ)^2 :=
    (h.approx q).trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h.den_lower q) _))
  refine ⟨i,hi,(abs_sub_le _ (rat f q:ℝ) _).trans ((add_le_add hu he).trans ?_)⟩
  rw [← add_div]
  norm_num

end BeyondBox.DigitPath
