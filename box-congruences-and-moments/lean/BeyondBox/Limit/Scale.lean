module

public import BeyondBox.Limit.Jordan

/-!
# Scaling both coordinates and their Jordan content
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Dilation
open scoped Topology

namespace Limit

variable {α u l A B C X δ t c ε η : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}

variable {R : ℝ → ℝ → Prop}

variable {a b x y : ℝ} {f g : ℝ → ℝ → ℝ}

variable {d e : ℝ} {D : ℝ → ℝ → Prop}

theorem Step.scale (h : Step C f A) (hd : 1 ≤ d) (he : 1 ≤ e) :
    Step C (fun x y => f (d*x) (e*y)) (A/(d*e)) := by
  have hd' := zero_lt_one.trans_le hd
  have he' := zero_lt_one.trans_le he
  induction h with
  | zero => rw [zero_div]; exact Step.zero
  | corner a b ha hb hu hv =>
    have hi : (fun x y => Limit.corner a b (d*x) (e*y)) = Limit.corner (a/d) (b/e) := by
      funext x y
      have hh : 0 < d*x ↔ 0 < x := mul_pos_iff_of_pos_left hd'
      have hj : 0 < e*y ↔ 0 < y := mul_pos_iff_of_pos_left he'
      simp only [Limit.corner,hh,hj,le_div_iff₀ hd',le_div_iff₀ he',mul_comm x d,mul_comm y e]
    rw [hi,← div_mul_div_comm]
    exact Step.corner _ _ (by positivity) (by positivity)
      ((div_le_self ha.le hd).trans hu) ((div_le_self hb.le he).trans hv)
  | add _ _ ih ig => rw [add_div]; exact ih.add ig
  | sub _ _ ih ig => rw [sub_div]; exact ih.sub ig

def scale (D : ℝ → ℝ → Prop) (d e x y : ℝ) := D (d*x) (e*y)

theorem Jordan.scale (h : Jordan D C A) (hd : 1 ≤ d) (he : 1 ≤ e) :
    Jordan (Limit.scale D d e) C (A/(d*e)) := by
  have hd' := zero_lt_one.trans_le hd
  have he' := zero_lt_one.trans_le he
  constructor
  · intro x y hx hy hz
    have hh := h.bounded (d*x) (e*y) (by positivity) (by positivity) hz
    exact ⟨(le_mul_of_one_le_left hx.le hd).trans hh.1,(le_mul_of_one_le_left hy.le he).trans hh.2⟩
  intro ε hε
  obtain ⟨f,g,a,b,hf,hg,ha,hb,h₀⟩ := h.content (ε*(d*e)) (by positivity)
  refine ⟨_,_,_,_,hf.scale hd he,hg.scale hd he,?_,?_,?_⟩
  · rw [sub_lt_iff_lt_add,← sub_lt_iff_lt_add',← sub_div,div_lt_iff₀ (by positivity)]
    linarith
  · rw [← sub_lt_iff_lt_add',← sub_div,div_lt_iff₀ (by positivity)]
    linarith
  intro x y hx hy
  exact h₀ (d*x) (e*y) (by positivity) (by positivity)

end Limit

end BeyondBox.Pairs
