module

public import BeyondBox.Dilation.Scarce

/-!
# All absolute divisor differences via bounded product weights
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Divisor BeyondBox.Pairs.Fourier
open scoped ContDiff Topology

namespace Dilation

variable {A B C D X δ t l q k K c u ε : ℝ} {r : ℚ} {Y i n : ℕ} {S : Finset ℕ}

variable {W V : Finset ℕ} {H : ℝ → ℂ}

theorem absolute (hv : V ⊆ W) (H : ℝ → ℂ) (X : ℝ) :
    ∑ w ∈ V, ‖value H w (-log X)‖ =
    ‖Size.evaluate W (Size.separated H (weight V H X) (-log X))‖ := by
  unfold Size.separated
  rw [Size.join,← sum_subset hv (f:=fun w => weight V H X w * value H w (-log X))
    (by intro i _ hi; simp [weight,hi])]
  have he : ∑ w ∈ V, weight V H X w * value H w (-log X) =
      ((∑ w ∈ V, ‖value H w (-log X)‖ : ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun w hw => by rw [weight,ite_eq_left hw,extract]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]

theorem sample_mono (hd : D ≤ C^2) (X c u : ℝ) (r : ℚ) :
    sample r u c X D ⊆ sample r u c X (C^2) := by
  intro i hi
  obtain ⟨hi,hh⟩ := mem_filter.mp hi
  obtain ⟨h,h'⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h,h'.trans (Nat.floor_mono
    (mul_le_mul_of_nonneg_right hd (sq_nonneg X)))⟩,hh⟩

theorem localize (hH : ∀ z, H z ≠ 0 → |z| ≤ A)
    (hx : 0 < X) (hd : 0 ≤ D) (ha : exp A ≤ C) (hb : D*exp A ≤ C) :
    scopedTo (Size.separated H (weight (sample r u c X D) H X) (-log X)) ⌊C*X⌋₊ ⌊C*X⌋₊ := by
  intro i j hi hj h
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hv : i*j ∈ sample r u c X D := by
    by_contra hv
    simp [Size.separated,weight,hv] at h
  have hp : (i:ℝ)*j ≤ D*X^2 := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hv).1).2).trans
      (Nat.floor_le (by positivity))
  have hz : H (-log X+log i) ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨hl,hu⟩ := abs_le.mp (hH _ hz)
  constructor
  · apply Nat.le_floor
    have he := exp_le_exp.mpr hu
    rw [exp_add,exp_neg,exp_log hx,exp_log hi',inv_mul_eq_div] at he
    exact (div_le_iff₀ hx).mp (he.trans ha)
  apply Nat.le_floor
  have he := exp_le_exp.mpr (show log X - log i ≤ A by linarith)
  rw [exp_sub,exp_log hx,exp_log hi'] at he
  have hl' := (div_le_iff₀ hi').mp he
  have hm := mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α:=ℝ) j)
  have hn := mul_le_mul_of_nonneg_left hp (exp_pos A).le
  apply le_of_mul_le_mul_left _ hx
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg X)]

end Dilation

end BeyondBox.Pairs
