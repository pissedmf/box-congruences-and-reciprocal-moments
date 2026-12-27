module

public import BeyondBox.CubicWeights.Riemann

/-!
# The product sample and the Riemann main term on three progressions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicWeights

open CubicFourier SquareSieve

variable {r H : ℝ} {m : ℕ}

theorem W_embed (hH : 0 < H) (hm : 0 < m) (r : ℝ) (a : Triple) (z : Lattice × ℤ) :
    (W r H (embed m a z) : ℂ) =
      tensor (seq (centre H m a.1 1) (H / m) r) (seq (centre H m a.2.1 0) (H / m) r) z.1 *
      seq (centre (H^3) m a.2.2 2) (H^3 / m) r z.2 := by
  have e := rescale hH hm 0 r a.2.1 z.1.2
  rw [sub_zero] at e
  simp only [W,window,embed,Complex.ofReal_mul,tensor]
  rw [rescale hH hm,e,rescale (pow_pos hH 3) hm]

def rectangle (hr : 0 < r) (hu : r ≤ 1) (hH : 0 < H) (hm : 0 < m) (a : Triple) :
    Rectangle (W r) H m a where
  D := block (centre H m a.1 1) (H / m) ×ˢ block (centre H m a.2.1 0) (H / m)
  Y := block (centre (H^3) m a.2.2 2) (H^3 / m)
  w := tensor (seq (centre H m a.1 1) (H / m) r) (seq (centre H m a.2.1 0) (H / m) r)
  g := seq (centre (H^3) m a.2.2 2) (H^3 / m) r
  bound x := by
    rw [tensor,norm_mul]
    have h : 0 < H / m := by positivity
    exact (mul_le_mul (seq_le hr h _ _) (seq_le hr h _ _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  support z hz := by
    have ne : (W r H (embed m a z) : ℂ) ≠ 0 := by exact_mod_cast hz
    rw [W_embed hH hm,tensor] at ne
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ne
    obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp h₁
    have hl : 0 < H / m := by positivity
    exact mem_product.mpr ⟨mem_product.mpr ⟨block_supported hr hu hl _ h₃,
      block_supported hr hu hl _ h₄⟩,block_supported hr hu (by positivity) _ h₂⟩
  weight := W_embed hH hm r a

theorem triple_error {x y z : ℂ} {E : ℝ} (hr : 0 < r) (hu : r ≤ 1) (he : 0 ≤ E)
    (hy : ‖y‖ ≤ 6) (hz : ‖z‖ ≤ 6) (hx' : ‖x - r‖ ≤ E) (hy' : ‖y - r‖ ≤ E)
    (hz' : ‖z - r‖ ≤ E) : ‖x * (y*z) - ((r^3 : ℝ) : ℂ)‖ ≤ 43 * E := by
  have e : x * (y*z) - ((r^3 : ℝ) : ℂ) =
      (x - r) * (y*z) + (r : ℂ) * ((y - r) * z) + (r : ℂ) ^ 2 * (z - r) := by push_cast; ring
  have hr' : ‖(r : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real,Real.norm_of_nonneg hr.le]
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul,norm_pow]
  have h₁ := mul_le_mul hx' (mul_le_mul hy hz (norm_nonneg _) (by norm_num)) (by positivity) he
  have h₂ := mul_le_mul hr' (mul_le_mul hy' hz (norm_nonneg _) he) (by positivity) zero_le_one
  have h₃ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr' 2) hz' (norm_nonneg _) (by norm_num)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

theorem length_le (hH : 1 ≤ H) (m : ℕ) : H / m ≤ H ^ 3 / m := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa using pow_le_pow_right₀ hH (by decide : 1 ≤ 3)

theorem rectangle_plain (hr : 0 < r) (hu : r ≤ 1) (hH : 0 < H) (hm : 0 < m)
    (p q t : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact t.Prime] (a : Triple) :
    ((rectangle hr hu hH hm a).grid p q t).plain (H / m) =
      mean (centre H m a.1 1) (H / m) r * mean (centre H m a.2.1 0) (H / m) r := by
  simp only [Grid.plain,Rectangle.grid,CubicFourier.progression,rectangle,mean,tensor,
    sum_product,← sum_mul_sum,div_mul_div_comm,sq]

theorem rectangle_riemann {M : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hH : 1 ≤ H) (hm : 0 < m)
    (hl : 1 ≤ H / m) (hM : 516 / r ≤ M)
    (p q t : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact t.Prime] (a : Triple) :
    ‖mean (centre (H^3) m a.2.2 2) (H^3 / m) r *
      ((rectangle hr hu (by linarith : 0 < H) hm a).grid p q t).plain (H / m) - ((r^3 : ℝ) : ℂ)‖ ≤
      M / (H / m) := by
  have h := length_le hH m
  have h0 : 0 < H/m := by linarith
  have e : (0 : ℝ) ≤ 12 / r := by positivity
  rw [rectangle_plain]
  refine (triple_error hr hu (by positivity : 0 ≤ 12 / r / (H/m)) (mean_le hr hl _)
    (mean_le hr hl _) ((mean_error hr hu (hl.trans h) _).trans
      (div_le_div_of_nonneg_left e h0 h)) (mean_error hr hu hl _) (mean_error hr hu hl _)).trans ?_
  rw [show 43 * (12 / r / (H / m)) = 516 / r / (H / m) by ring]
  exact div_le_div_of_nonneg_right hM h0.le

end BeyondBox.CubicWeights
