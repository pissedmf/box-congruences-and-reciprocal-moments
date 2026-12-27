module

public import BeyondBox.SparseSieve.Failure
public import BeyondBox.SparseSieve.Projection
public import BeyondBox.SparseSieve.Drift
public import BeyondBox.SparseSieve.Band

/-!
# Uniform power windows for the rectangle, target and denominator
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter

def cutoff (L c : ℝ) (q : ℕ) := ⌊threshold L c * q⌋₊

variable {L s c x y : ℝ} {q : ℕ}

theorem Shape.sizes (h : Shape L x y q) (hs : 0 < s) (hc : s/2 ≤ c)
    (hw : 2*mag L 17 ≤ s/2 * mag L 17.9) :
    Sizes L (width L x) (width L y) q (cutoff L c q) := by
  refine ⟨h.pos,h.mlo,h.nlo,h.left.trans h.roomy,h.right.trans h.roomy,h.qgt,h.qhi,h.rf,?_⟩
  have hm : 2*mag L 17 ≤ threshold L c * q := by
    refine hw.trans ?_
    rw [threshold,div_mul_eq_mul_div c,mul_div_assoc c]
    have h₁ := div_le_div_of_nonneg_right h.qlo (mag_pos L 22).le
    rw [mag_div,show (39.9:ℝ)-22=17.9 by norm_num] at h₁
    exact mul_le_mul hc h₁ (mag_pos _ _).le (by linarith)
  unfold cutoff
  linarith [Nat.lt_floor_add_one (threshold L c * q),mag_one h.pos (by norm_num : (0:ℝ)<17)]

theorem eventual_shape {α : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ 2) (hy' : y ≤ 2) :
    ∀ᶠ L : ℝ in atTop, ∀ r b : ℚ, Basis α L r b →
      ∀ v ∈ family r.den b.den (mag L 8.9) (mag L 7.48),
        Shape L x y (form r.den b.den v) := by
  filter_upwards [width_lower hx,width_lower hy,mag_absorb 4
    (show (39.901:ℝ)<39.91 by norm_num),mag_absorb 2 (show (20:ℝ)<21 by norm_num),
    eventually_gt_atTop (0:ℝ)] with L h₁ h₂ h₃ h₄ hL
  intro r b h v hv
  obtain ⟨hg,_,_,_,_,hr⟩ := mem_filter.mp hv
  refine ⟨hL,h₄,hx,hx',hy,hy',h₁,h₂,?_,sieve_size (h.grow.trans h.high) h.high h₃ hg,hr⟩
  have hl := ((mem_grid (mag_pos _ _).le).mp hg).1.1.le
  have hc := mul_le_mul hl (h.q₀ hL.le) (mag_pos _ _).le (by positivity)
  rw [mag_mul,show (8.9:ℝ)+31=39.9 by norm_num] at hc
  rw [form,Nat.cast_add,Nat.cast_mul]
  exact hc.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

end BeyondBox.SparseSieve
