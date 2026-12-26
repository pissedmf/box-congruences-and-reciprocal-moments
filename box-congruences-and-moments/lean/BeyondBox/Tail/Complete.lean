module

public import BeyondBox.Tail.Scale

/-!
# Distribution and counting with the precise period error retained
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

variable (g : Range C X δ r)
include g

theorem Range.periods (hd : 1 ≤ D) :
    Distribution (products r C X D) (volume C X D)
      (4+(3*C^2+4*C)*exp ((1-δ)*log X)/D) := by
  have hx := g.xp
  have hc := g.cp
  have hp := zero_lt_one.trans_le hd
  have hq : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hl := g.arc hd
  have hh := progression r (-2*gap C X D) (show 0 ≤ top C X D by unfold top; positivity)
    (by linarith [hl.1]) hl.2
  rw [identity hx hp] at hh
  intro d h
  refine (hh d h).trans ?_
  calc
    _ = 4 + (3*C^2*(X^2/r.den)+4*C*(r.den/X))/D := by
      unfold top gap; field_simp; ring
    _ ≤ _ := by rw [add_mul (3*C^2)]; gcongr <;> first | exact g.window.first hx | exact g.window.second hx

theorem Range.raw (hd : 1 ≤ D) (hi : D ≤ C^2*exp ((1-δ)*log X)) :
    ((products r C X D).card:ℝ) ≤
      volume C X D + (7*C^2+4*C)*exp ((1-δ)*log X)/D := by
  have hh := g.periods hd 1 (by decide)
  simp only [multiples,one_dvd,filter_true,Nat.cast_one,div_one,abs_le] at hh
  have he : 4 ≤ 4*C^2*exp ((1-δ)*log X)/D :=
    (le_div_iff₀ (zero_lt_one.trans_le hd)).mpr (by linarith)
  rw [show (7*C^2+4*C)*exp ((1-δ)*log X)/D =
    4*C^2*exp ((1-δ)*log X)/D + (3*C^2+4*C)*exp ((1-δ)*log X)/D by ring]
  linarith

theorem Range.small_product {w : ℕ} (hd : 1 ≤ D) (hw : w ∈ products r C X D) :
    0 < w ∧ (w:ℝ) ≤ X^3 := by
  have hp := zero_lt_one.trans_le hd
  have hx := g.xp
  obtain ⟨hw,hu⟩ := mem_Icc.mp (mem_filter.mp hw).1
  refine ⟨hw,(Nat.cast_le.mpr hu).trans ((Nat.floor_le
    (show 0 ≤ top C X D by unfold top; positivity)).trans ?_)⟩
  unfold top
  exact (div_le_self (by positivity) hd).trans
    ((mul_le_mul_of_nonneg_right g.cx (sq_nonneg X)).trans_eq (by ring))

end Tail

end BeyondBox.Pairs
