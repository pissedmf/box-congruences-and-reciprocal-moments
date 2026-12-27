module

public import BeyondBox.BilliardLaw.Comparison

/-!
# Balanced product bounds and Ford's estimate
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

theorem Balanced.bounds {i n : ℕ} (hn : Balanced i n) :
    X i ≤ (n : ℝ) ∧ (n : ℝ) ≤ (121 / 100) * X i := by
  obtain ⟨u,v,rfl,hu,hu',hv,hv'⟩ := hn
  rw [Nat.cast_mul]
  constructor
  · exact (sq_sqrt (X_pos i).le).symm.le.trans <|
      by rw [sq]; exact mul_le_mul hu hv (sqrt_nonneg _) (Nat.cast_nonneg _)
  · refine (mul_le_mul_of_nonneg hu' hv' (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← sq, mul_pow, sq_sqrt (X_pos i).le]
    exact le_of_eq (by ring)

theorem Balanced.pos {i n : ℕ} (hn : Balanced i n) : 0 < n := by
  exact_mod_cast (X_pos i).trans_le hn.bounds.1

theorem Balanced.interval {i n : ℕ} (hn : Balanced i n) :
    n ∈ intervalDivisors (2 * X i) (9 / 10 * √(X i)) := by
  have hp := hn.pos
  have hu := hn.bounds.2
  have hX := X_pos i
  have hs := sqrt_pos_of_pos hX
  obtain ⟨u,v,rfl,hl,hr,_,_⟩ := hn
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by linarith))),
    hp, u, dvd_mul_right _ _, by linarith, by linarith⟩

/-- A form of Ford's input uniform in all divisor intervals above a
fixed power of the main scale. -/
theorem ford_uniform (hF : FordUpper) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ i : ℕ in atTop, ∀ x y : ℝ, 0 < y → i / 10 ≤ log y →
      y ^ 2 ≤ x → ((intervalDivisors x y).card : ℝ) ≤ U * x * density i := by
  obtain ⟨C,hC,hF⟩ := hF
  refine ⟨C * kernel (1/10) (1/2), mul_pos hC (kernel_pos (by norm_num) (by norm_num)), ?_⟩
  have ht : Tendsto (fun i : ℕ => log i) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2 * log 10),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (10 * log 100), eventually_ge_atTop 2]
    with i hl hi hi'
  intro x y hy hy' hx
  have hx' := lt_of_lt_of_le (sq_pos_of_pos hy) hx
  have hy₀ := (log_le_log_iff (by norm_num : (0 : ℝ) < 100) hy).mp (by linarith)
  have hi₀ : 1 < (i : ℝ) := by exact_mod_cast (show 1 < i by omega)
  have hi₁ : (0 : ℝ) < i := by linarith
  have hy₁ := log_le_log (by positivity) hy'
  rw [log_div hi₁.ne' (by norm_num)] at hy₁
  have h := kernel_le (X := log y) (Y := log (log y)) hi₁ (log_pos hi₀)
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith) (by linarith)
  refine (hF x y hy₀ hx).trans ?_
  rw [mul_assoc (C * x)]
  refine (mul_le_mul_of_nonneg_left h (mul_pos hC hx').le).trans ?_
  change C * x * (kernel (1/10) (1/2) * density i) ≤ _
  exact le_of_eq (by ring)

theorem balanced_upper (hF : FordUpper) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ i : ℕ in atTop, ∀ B : Finset ℕ,
      (∀ n ∈ B, Balanced i n) → (B.card : ℝ) ≤ U * (X i * density i) := by
  obtain ⟨U,hU,hF⟩ := ford_uniform hF
  refine ⟨2 * U, by positivity, ?_⟩
  filter_upwards [hF, tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (-10 * log (9 / 10))] with i h hi
  intro B hB
  have hx := X_pos i
  have hy : 0 < 9 / 10 * √(X i) := by positivity
  have hsize : (9 / 10 * √(X i)) ^ 2 ≤ 2 * X i := by
    rw [mul_pow, sq_sqrt hx.le]
    linarith
  have hlog : (i : ℝ) / 10 ≤ log (9 / 10 * √(X i)) := by
    rw [log_mul (by positivity) (by positivity), log_sqrt hx.le, X_log]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i)
      (show 0 ≤ log 2 - 1/2 by linarith [log_two_gt_d9])]
  have hcard := card_le_card (show B ⊆ intervalDivisors (2 * X i) (9 / 10 * √(X i)) from
    fun n hn => (hB n hn).interval)
  exact (Nat.cast_le.mpr hcard).trans ((h _ _ hy hlog hsize).trans (le_of_eq (by ring)))

theorem goodPairs_card {B : Finset ℕ} : (goodPairs B).card ≤ B.card ^ 2 := by
  rw [sq, ← card_product]
  exact card_le_card (filter_subset _ _)

theorem goodPairs_spec {B : Finset ℕ} {p : ℕ × ℕ} (h : p ∈ goodPairs B) :
    p.1 ∈ B ∧ p.2 ∈ B ∧ p.1.Coprime p.2 := by
  obtain ⟨hp,hc⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp hp).1, (mem_product.mp hp).2, hc⟩

end BeyondBox.BilliardLaw
