module

public import BeyondBox.Hyperbola.Scale

/-!
# Eliminating the unit density by comparison with a full box
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Endpoint
open scoped Topology

namespace Hyperbola

variable {a h : ℤ} {q d j b u v m n : ℕ} {x X y Y U V Z C : ℝ}

variable {D : ℝ}

/-- The same unknown density occurs at both scales. -/
theorem contrast {k l : ℕ} (hl : Local Z (q/d) a h D) (r : Range Z C q)
    (hd : d ∣ q) (hm : m ∣ d) (hn : n ∣ d) (hmn : d ≤ m*l) (hnm : d ≤ n*k)
    (hx : 0 ≤ x) (hX : x ≤ X) (ht : X ≤ C*Z^200)
    (hy : 0 ≤ y) (hY : y ≤ Y) (hu : Y ≤ C*Z^200) :
    |count a h (q/d) (x/m) (X/m) (y/n) (Y/n) -
      ((X-x)/q*((Y-y)/q))*count a h (q/d) 0 (q/m:ℝ) 0 (q/n:ℝ)| ≤
      2 * (factor C Z l * (factor C Z k * (Z*√((q/d:ℕ):ℝ)))) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast r.pos
  have hz := zero_le_one.trans r.one
  have hp := quotient_pos r.pos hd
  have hs := Nat.pos_of_dvd_of_pos hd r.pos
  have hi := Nat.pos_of_dvd_of_pos hm hs
  have hj := Nat.pos_of_dvd_of_pos hn hs
  obtain ⟨h₁,h₂⟩ := r.factor_le hd hm hmn hx hX ht
  obtain ⟨h₃,h₄⟩ := r.factor_le hd hn hnm hy hY hu
  have hf := hl.global hp hz (show 0 ≤ x/m by positivity)
    (div_le_div_of_nonneg_right hX (Nat.cast_nonneg m)) (show 0 ≤ y/n by positivity)
    (div_le_div_of_nonneg_right hY (Nat.cast_nonneg n))
  have hg := hl.global hp hz le_rfl (show 0 ≤ (q:ℝ)/m by positivity) le_rfl
    (show 0 ≤ (q:ℝ)/n by positivity)
  have hp₁ := hx.trans hX
  have hp₂ := hy.trans hY
  have hc := zero_le_one.trans r.c
  have hk := sub_nonneg.mpr hX
  have hk' := sub_nonneg.mpr hY
  have h₅ : 0 ≤ factor C Z l := by unfold factor; positivity
  have ha := hf.trans (mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₃ (by positivity))
    (by positivity) h₅)
  let P := (X-x)/q*((Y-y)/q)
  have hm' : 0 ≤ P := by unfold P; positivity
  have hb := mul_le_mul_of_nonneg_left hg hm'
  rw [← abs_of_nonneg hm',← abs_mul,abs_of_nonneg hm'] at hb
  have hh := mul_le_mul h₂ (mul_le_mul_of_nonneg_right h₄
    (show (0:ℝ) ≤ Z*√((q/d:ℕ):ℝ) by positivity)) (by positivity) h₅
  have hc' : (X/m-x/m)*(Y/n-y/n)*D = P*((q/m-0)*(q/n-0)*D) := by
    unfold P
    field_simp
    ring
  rw [hc'] at ha
  rw [abs_le] at ha hb ⊢
  unfold P at *
  constructor <;> linarith only [ha,hb,hh]

end Hyperbola

end BeyondBox.Pairs
