module

public import BeyondBox.Hooley.Irrational

/-!
# Uniform estimates down to the first integer scale
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.Hooley

open Size

open BeyondBox.MovingObstruction

variable {α t c C η δ : ℝ}

theorem loss_one_pos : 0 < loss 1 := by
  have h : 1 < log (10*1) := (lt_log_iff_exp_lt (by norm_num)).mpr
    (by linarith [exp_one_lt_d9])
  exact Real.rpow_pos_of_pos (log_pos h) _

theorem trivial_block (a z : ℤ) (m q k : ℕ) :
    Targets.block a z q m m k ≤ (m:ℝ)^2 * k := by
  unfold Targets.block
  have h (i j : ℕ) : (((segmentN k).filter fun t : ℕ =>
      a*i*j ≡ z+t [ZMOD (q:ℤ)]).card:ℝ) ≤ k := by
    refine Nat.cast_le.mpr ?_
    exact (card_filter_le _ _).trans_eq (segment_card k)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans_eq ?_
  rw [sum_const,sum_const,segment_card,nsmul_eq_mul,nsmul_eq_mul]
  ring

/-- The consecutive target estimate with a single constant for every positive N. -/
theorem consecutive_all (mean : Mean) (sieve : CKPS)
    (hη : 0 < η) (hδ : 0 < δ) (hC : 1 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 1 ≤ n → ∀ q k : ℕ, ∀ a z : ℤ,
      0 < q → IsCoprime a (q:ℤ) → (q:ℝ) ≤ (n:ℝ)^(2-δ) → (n:ℝ)^η ≤ k →
      Targets.block a z q ⌊C*n⌋₊ ⌊C*n⌋₊ k ≤ L * (n:ℝ)^2 * ((k:ℝ)/q) * loss n := by
  obtain ⟨K,hK,h⟩ := consecutive mean sieve hη hδ hC
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  let L := max K (C^2 * (M:ℝ)^2 / loss 1)
  have hL : K ≤ L := le_max_left _ _
  have hp := hK.trans_le hL
  refine ⟨L,hp,?_⟩
  intro n hn q k a z hq ha hr hk
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := loss_mono le_rfl hn'
  have hpos := loss_one_pos.trans_le hl
  rcases le_or_gt M n with hm|hm
  · refine (hM n hm q k a z hq ha hr hk).trans ?_
    gcongr
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqM : (q:ℝ) ≤ (M:ℝ)^2 := by
    calc
      _ ≤ (n:ℝ)^(2:ℝ) := hr.trans (rpow_le_rpow_of_exponent_le hn' (by linarith))
      _ ≤ _ := by
        rw [rpow_two]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm.le) 2
  have hX : C^2 * q ≤ L * loss n := by
    have h₁ : C^2 * (M:ℝ)^2 ≤ L * loss 1 :=
      (div_le_iff₀ loss_one_pos).mp (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hqM (sq_nonneg C)).trans
      (h₁.trans (mul_le_mul_of_nonneg_left hl hp.le))
  have hb := side_sq hC n
  rw [Nat.cast_pow] at hb
  refine (trivial_block a z _ q k).trans ?_
  calc
    _ ≤ C^2 * (n:ℝ)^2 * k := by gcongr
    _ = C^2*q * (n:ℝ)^2 * ((k:ℝ)/q) := by field_simp
    _ ≤ L*loss n * (n:ℝ)^2 * ((k:ℝ)/q) := by gcongr
    _ = _ := by ring

/-- A single constant for every N, every arc center and every permitted width. -/
theorem irrational_all (mean : Mean) (sieve : CKPS) (hi : Irrational α) (ht : 0 < t)
    (h : t < criticalScale α) (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 1 ≤ n → ∀ u p : ℝ, c*(n:ℝ)^(-t) ≤ p →
      ∀ P : ℕ → Prop, (∀ w, P w → Limit.closed α u p w) →
      ((chosen P ⌊C*n⌋₊).card:ℝ) ≤ L * (n:ℝ)^2 * p * loss n := by
  obtain ⟨K,hK,hS⟩ := irrational_square mean sieve hi ht h hc hC
  obtain ⟨M,hM⟩ := eventually_atTop.mp hS
  let L := max K (C^2 * (M:ℝ)^t / (c*loss 1))
  have hL : K ≤ L := le_max_left _ _
  have hp := hK.trans_le hL
  refine ⟨L,hp,?_⟩
  intro n hn u p hw P hP
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp := zero_lt_one.trans_le hn'
  have hl := loss_mono le_rfl hn'
  have hpos := loss_one_pos.trans_le hl
  have hw' := (mul_pos hc (rpow_pos_of_pos hnp (-t))).trans_le hw
  rcases le_or_gt M n with hm|hm
  · refine (hM n hm u p hw P hP).trans ?_
    gcongr
  have ht' := rpow_pos_of_pos hnp t
  rw [rpow_neg hnp.le,← div_eq_mul_inv,div_le_iff₀ ht'] at hw
  have hX : C^2 ≤ L * p * loss n := by
    have h₁ : C^2 * (M:ℝ)^t ≤ L * (c * loss 1) :=
      (div_le_iff₀ (mul_pos hc loss_one_pos)).mp (le_max_right _ _)
    apply (mul_le_mul_iff_left₀ ht').mp
    calc
      _ ≤ C^2 * (M:ℝ)^t := mul_le_mul_of_nonneg_left
        (rpow_le_rpow hnp.le (Nat.cast_le.mpr hm.le) ht.le) (sq_nonneg _)
      _ ≤ _ := h₁
      _ ≤ L * (p*(n:ℝ)^t * loss n) := by
        have := loss_one_pos
        gcongr
      _ = _ := by ring
  have hb := side_sq hC n
  rw [Nat.cast_pow] at hb
  refine (chosen_le P _).trans (hb.trans ?_)
  exact (mul_le_mul_of_nonneg_right hX (sq_nonneg (n:ℝ))).trans_eq (by ring)

end BeyondBox.Hooley
