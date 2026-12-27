module

public import BeyondBox.RadicalBound.Exact

/-!
# The quantitative cutoffs in the small-radical chapter
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real

variable {A : Type*} {H : A → ℝ} {F k m : A → ℕ} {n j : ℕ}

/-- Both lower bounds on the radical loss at once, with the same
coefficient constant. Here `X` is the actual bound on the kernel. -/
theorem Growth.weight_lower (g : Growth H F n) (hf : ∀ x, F x = k x * m x ^ 2)
    {X : ℝ} (x : A) (hk : (k x : ℝ) ≤ X) :
    max (m x : ℝ) (H x ^ ((n : ℝ) / 2) * X ^ (-1/2 : ℝ)) ≤
      exp g.cost * weight H F n x := by
  obtain ⟨hk₀, hm₀⟩ := g.factors_pos hf x
  have h₀ : 0 < (k x : ℝ) := by exact_mod_cast hk₀
  have hX := h₀.trans_le hk
  have hw := g.weight_pos x
  have hx := g.height_pos x
  apply max_le
  · rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (exp_pos _).ne' hw.ne', log_exp, g.log_weight (j := 0)]
    have hs := g.score_square (j := 0) hf x
    simp only [Nat.cast_zero, zero_mul] at hs ⊢
    linarith only [hs]
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (exp_pos _).ne' hw.ne', log_exp, g.log_weight (j := 0),
    log_mul (rpow_pos_of_pos hx _).ne' (rpow_pos_of_pos hX _).ne',
    log_rpow hx, log_rpow hX]
  have hs := g.score_kernel (j := 0) hf x
  simp only [Nat.cast_zero, zero_mul] at hs ⊢
  linarith only [hs, log_le_log h₀ hk, g.nonneg]

/-- An explicit polynomial height cap before any shell sum. -/
theorem Growth.height_cap (g : Growth H F n) (hf : ∀ x, F x = k x * m x ^ 2)
    (hn : 2 * j < n) (hp : Pointwise H F n j) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ x, (k x : ℝ) ≤ T ^ (n : ℝ) →
      H x ≤ C * T ^ (2 * n : ℝ) := by
  obtain ⟨B, -, h⟩ := g.log_height_cutoff hf hn hp
  refine ⟨exp B, exp_pos _, fun T hT x hk => ?_⟩
  have ht := zero_lt_one.trans_le hT
  have h₀ : 0 < (k x : ℝ) := by exact_mod_cast (g.factors_pos hf x).1
  have hl := (le_rpow_iff_log_le h₀ ht).mp hk
  rw [← log_le_log_iff (g.height_pos x) (by positivity),
    log_mul (exp_pos _).ne' (rpow_pos_of_pos ht _).ne', log_exp, log_rpow ht]
  linarith only [h x, hl]

/-- The full dyadic population bound at the high end, including the
constant term for shells with a small main factor. -/
theorem Density.kernel_shell (hd : Density H F n j) (g : Growth H F n)
    (hf : ∀ x, F x = k x * m x ^ 2) (hn : 2 * j < n) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, 1 ≤ T → 1 ≤ R →
      CardBound {x | R ≤ H x ∧ H x < 2 * R ∧ (k x : ℝ) ≤ T ^ (n : ℝ)}
        (C * R ^ ε * (1 + T ^ ((n : ℝ) / 2) * R ^ ((j : ℝ) - n / 2))) := by
  obtain ⟨C, hC, h⟩ := hd ε he
  refine ⟨C * exp (g.cost / 2) * 2 ^ ε, by positivity, fun T R hT hR => ?_⟩
  have ht := zero_lt_one.trans_le hT
  have hr := zero_lt_one.trans_le hR
  have hr' : 1 ≤ 2 * R := by linarith
  have hr₀ := zero_lt_one.trans_le hr'
  let a := T ^ ((n : ℝ) / 2) * R ^ ((j : ℝ) - n / 2)
  have ha : 0 < a := by unfold a; positivity
  have ha' : 1 ≤ 1 + a := le_add_of_nonneg_right ha.le
  have hu : log a ≤ log (1 + a) :=
    log_le_log ha (le_add_of_nonneg_left zero_le_one)
  unfold a at hu
  rw [log_mul (rpow_pos_of_pos ht _).ne' (rpow_pos_of_pos hr _).ne',
    log_rpow ht, log_rpow hr] at hu
  have hgap : 0 ≤ (n : ℝ) / 2 - j := by
    have h₀ : (2 : ℝ) * j < n := by exact_mod_cast hn
    linarith
  apply CardBound.of_finsets
  intro U hU
  have hb := h (log (2 * R)) (g.cost / 2 + log (1 + a)) (log_nonneg hr')
    (add_nonneg (div_nonneg g.nonneg (by norm_num : (0 : ℝ) ≤ 2))
      (log_nonneg ha')) U (fun x hx => by
      obtain ⟨h₁, h₂, h₃⟩ := hU x hx
      have hk : 0 < (k x : ℝ) := by exact_mod_cast (g.factors_pos hf x).1
      have hl := (le_rpow_iff_log_le hk ht).mp h₃
      refine ⟨log_le_log (g.height_pos x) h₂.le, ?_⟩
      unfold a
      linarith only [hl, hu, g.score_kernel (j := j) hf x,
        mul_le_mul_of_nonneg_left (log_le_log hr h₁) hgap])
  rw [exp_add, exp_add, exp_log (zero_lt_one.trans_le ha'),
    mul_comm ε, ← rpow_def_of_pos hr₀, mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le] at hb
  exact hb.trans_eq (by unfold a; ring)

/-- Below the height cap the exponent loss can be made arbitrarily
small. The hypothesis on `α` covers the small powers in the paper. -/
theorem Density.square_tail (hd : Density H F n j) (g : Growth H F n)
    (hf : ∀ x, F x = k x * m x ^ 2) {δ α ε : ℝ} (hδ : 0 ≤ δ)
    (hα : α ≤ (j : ℝ) * (1 + δ)) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      CardBound {x | H x ≤ T ^ (1 + δ) ∧ T ^ α < (m x : ℝ)}
        (C * T ^ ((j : ℝ) * (1 + δ) - α + ε)) := by
  have hd₀ : 0 < 1 + δ := by positivity
  obtain ⟨C, hC, h⟩ := hd (ε / (1 + δ)) (div_pos he hd₀)
  refine ⟨C * exp g.cost, by positivity, fun T hT => ?_⟩
  have ht := zero_lt_one.trans_le hT
  have hl := log_nonneg hT
  apply CardBound.of_finsets
  intro U hU
  have hb := h ((1 + δ) * log T)
    (g.cost + ((j : ℝ) * (1 + δ) - α) * log T) (by positivity)
    (add_nonneg g.nonneg (mul_nonneg (sub_nonneg.mpr hα) hl)) U (fun x hx => by
      obtain ⟨h₁, h₂⟩ := hU x hx
      have hm : 0 < (m x : ℝ) := by exact_mod_cast (g.factors_pos hf x).2
      have hi := (le_rpow_iff_log_le (g.height_pos x) ht).mp h₁
      have hj := (rpow_le_iff_le_log ht hm).mp h₂.le
      constructor
      · linarith only [hi]
      linarith only [hj, g.score_square (j := j) hf x,
        mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) j)])
  rw [← mul_assoc (ε / (1 + δ)) (1 + δ), div_mul_cancel₀ _ hd₀.ne'] at hb
  rw [mul_assoc, rpow_def_of_pos ht, ← exp_add]
  exact hb.trans_eq (by ring_nf)

end BeyondBox.RadicalBound
