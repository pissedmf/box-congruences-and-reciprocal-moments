module

public import BeyondBox.ProjectedBoxes.Projection
public import BeyondBox.ProjectedBoxes.Widths

/-!
# The determinant and every integral direction on a proper tile
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open Real

variable {p : ℕ} {a b c : ZMod p} {ξ : ℝ}

def gauge (w : ℕ) (u v : ℤ) : ℝ := max (|(u : ℝ)| / w) (|(v : ℝ)| / w)

def degree (a b : ZMod p) (ξ : ℝ) (w : ℕ) (u v : ℤ) :=
  -log (gauge w u v) - if a*u + b*v = 0 then 0 else (1/2-ξ)*log p

private theorem scale_le (w : ℕ) (hw : 0 < w) {u v : ℤ} (hne : u ≠ 0 ∨ v ≠ 0) :
    ((w:ℝ)*w)⁻¹ ≤ gauge w u v := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have h : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  apply le_trans (b := 1/(w:ℝ))
  · rw [← one_div]
    exact one_div_le_one_div_of_le h (le_mul_of_one_le_right h.le hw')
  have ha {z : ℤ} (hz : z ≠ 0) : (1:ℝ) ≤ |(z:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |z| from Int.add_one_le_iff.mpr (abs_pos.mpr hz))
  rcases hne with hu | hv
  · exact le_max_of_le_left (div_le_div_of_nonneg_right (ha hu) h.le)
  · exact le_max_of_le_right (div_le_div_of_nonneg_right (ha hv) h.le)

theorem proper_gauge {w : ℕ} (hw : 0 < w) (h : Proper a b c w w)
    {u v : ℤ} (hne : u ≠ 0 ∨ v ≠ 0) (he : a*u + b*v = 0) :
    1 ≤ gauge w u v := by
  by_contra! H
  have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  have f {z : ℤ} (hz : |(z:ℝ)| / w < 1) : |z| < (w:ℤ) := by
    exact_mod_cast (div_lt_one hw').mp hz
  obtain ⟨hu,hv⟩ := max_lt_iff.mp H
  obtain ⟨rfl,rfl⟩ := h.kernel (f hu) (f hv) he
  simp at hne

theorem determinant (hp : 1 < p) (hξ : 0 < ξ) (hξ' : ξ < 1/8) :
    let w := side p (1/4-ξ)
    log ((w:ℝ)*w) - (1/2-ξ)*log p < 0 ∧
      log (side p (1/2-2*ξ) : ℝ) - (1/2-ξ)*log p < 0 := by
  intro w
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp
  have hl := Real.log_pos hp'
  have h : 0 < (p:ℝ) := zero_lt_one.trans hp'
  have hw : 0 < (w:ℝ) := Nat.cast_pos.mpr (side_pos hp (by linarith))
  have hz : 0 < (side p (1/2-2*ξ) : ℝ) := Nat.cast_pos.mpr (side_pos hp (by linarith))
  have h₁ := Real.log_le_log hw (side_upper p (1/4-ξ))
  have h₂ := Real.log_le_log hz (side_upper p (1/2-2*ξ))
  rw [Real.log_rpow h] at h₁ h₂
  rw [Real.log_mul hw.ne' hw.ne']
  constructor <;> nlinarith [mul_pos hξ hl]

/-- The explicit logarithmic expression in the synthesis is nonpositive.
In the visible case it has the strict margin of the determinant. This
holds for every nonzero integral direction, hence also a primitive one. -/
theorem direction_bound (hp : 1 < p) (hξ : 0 < ξ) (hξ' : ξ < 1/8)
    (h : Proper a b c (side p (1/4)) (side p (1/4)))
    {u v : ℤ} (hne : u ≠ 0 ∨ v ≠ 0) :
    let w := side p (1/4-ξ)
    degree a b ξ w u v ≤ 0 ∧ (a*u + b*v ≠ 0 → degree a b ξ w u v < 0) := by
  intro w
  have hw : 0 < w := side_pos hp (by linarith)
  by_cases he : a*u + b*v = 0
  · have hg := proper_gauge hw (h.shorten (side_shorten hp hξ.le _)
      (side_shorten hp hξ.le _)) hne he
    rw [degree, ite_eq_left he, sub_zero]
    exact ⟨neg_nonpos.mpr (Real.log_nonneg hg),fun hh => (hh he).elim⟩
  · have hs : log (((w:ℝ)*w)⁻¹) ≤ log (gauge w u v) :=
      Real.log_le_log (by positivity) (scale_le w hw hne)
    rw [Real.log_inv] at hs
    have hc : degree a b ξ w u v < 0 := by
      rw [degree, ite_eq_right he]
      have hd : log ((w:ℝ)*w) - (1/2-ξ)*log p < 0 := (determinant hp hξ hξ').1
      linarith
    exact ⟨hc.le,fun _ => hc⟩

end BeyondBox.ProjectedBoxes
