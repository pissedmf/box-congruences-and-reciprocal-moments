module

public import BeyondBox.DigitPath.Frost

/-!
# Choosing digits in proportion to their continued-fraction cylinder lengths
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


def factor (b d q j : ℕ) : ℚ :=
  ((q:ℚ)+d)*(((b:ℚ)+1)*q+d) /
    (b * ((j:ℚ)*q+d) * (((j:ℚ)+1)*q+d))

theorem factor_sum {b q : ℕ} (hb : 0 < b) (d : ℕ) (hq : 0 < q) :
    ∑ j ∈ Icc 1 b, factor b d q j = 1 := by
  let g (j : ℕ) : ℚ := -(((q:ℚ)+d)*(((b:ℚ)+1)*q+d)) /
    (b*q*((j:ℚ)*q+d))
  have hv (j) (hj : j ∈ Icc 1 b) : factor b d q j = g (j+1) - g j := by
    have hj' := (mem_Icc.mp hj).1
    unfold factor g
    rw [Nat.cast_succ]
    field_simp
    ring
  rw [sum_congr rfl hv,Finset.sum_Icc_sub hb g]
  unfold g
  rw [Nat.cast_succ,Nat.cast_one]
  field_simp
  ring

def lengthLaw (B : ℕ → ℕ) (hB : ∀ n, 0 < B n) : Law where
  B := B
  Bpos := hB
  w := fun n d q j => factor (B n) d q j
  pos := by
    intro n d q hq _ j hj
    have hj' := (mem_Icc.mp hj).1
    have hb := hB n
    unfold factor
    positivity
  total := fun n d q hq _ => factor_sum (hB n) d hq

variable {B : ℕ → ℕ} {hB : ∀ n, 0 < B n} {p : Frame}

private def loss (b : ℕ) := ((b:ℝ)+2)/b

private theorem loss_bound {b : ℕ} (hb : 0 < b) : loss b ≤ 3 := by
  have h : (1:ℝ) ≤ b := by exact_mod_cast hb
  rw [loss,div_le_iff₀ (by positivity : 0 < (b:ℝ))]
  linarith

private theorem factor_bound (h : Sound p) {b j : ℕ} (hb : 0 < b) (hj : 1 ≤ j) :
    width p * (factor b p.last p.den j:ℝ) ≤ loss b * width (p.advance j) := by
  have hp := h.pos
  have hq := h.den_pos
  have hd : (p.last:ℝ) ≤ p.den := by exact_mod_cast h.last
  unfold width loss factor
  simp only [Frame.advance]
  push_cast
  rw [show ((j:ℝ)+1)*p.den+p.last = (j:ℝ)*p.den+p.last+p.den by ring]
  field_simp
  linarith

private theorem factor_growth {v : Node} (h : (lengthLaw B hB).Legal v) {k : ℕ}
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hlo : ∀ n ≥ k, loss (B n) ≤ (2:ℝ)^ξ) :
    (v.mass:ℝ) ≤ (3:ℝ)^(min v.level k) * ((2:ℝ)^ξ)^v.level * width v.p := by
  induction h with
  | root => simp [root,start,width]
  | @step v h j hj ih =>
    have hm : 0 ≤ ((lengthLaw B hB).weight v j:ℝ) := by exact_mod_cast (h.weight_pos hj).le
    let b := B v.level
    let u := (2:ℝ)^ξ
    have hu : 1 ≤ u := Real.one_le_rpow (by norm_num) hξ
    have hl : (3:ℝ)^(min v.level k) * loss b ≤ 3^(min (v.level+1) k) * u := by
      by_cases hh : k ≤ v.level
      · rw [min_eq_right hh,min_eq_right (by omega : k ≤ v.level+1)]
        exact mul_le_mul_of_nonneg_left (hlo _ hh) (by positivity)
      rw [min_eq_left (by omega : v.level ≤ k),min_eq_left (by omega : v.level+1 ≤ k),pow_succ]
      exact (mul_le_mul_of_nonneg_left (loss_bound (hB _)) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hu)
    change ((v.mass * (lengthLaw B hB).weight v j : ℚ):ℝ) ≤
      3^(min (v.level+1) k) * u^(v.level+1) * width (v.p.advance j)
    rw [Rat.cast_mul]
    refine (mul_le_mul_of_nonneg_right ih hm).trans ?_
    rw [mul_assoc (_*_) (width _) _]
    refine (mul_le_mul_of_nonneg_left (factor_bound h.sound (hB v.level) (mem_Icc.mp hj).1)
      (show 0 ≤ (3:ℝ)^(min v.level k)*((2:ℝ)^ξ)^v.level by positivity)).trans ?_
    have hp : 0 ≤ u := zero_le_one.trans hu
    have hw : 0 ≤ width (v.p.advance j) := by unfold width; positivity
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
      (pow_nonneg hp v.level)) hw
    dsimp only [b,u] at he ⊢
    rw [pow_succ ((2:ℝ)^ξ) v.level]
    linarith

theorem length_density {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) {k : ℕ}
    (hlo : ∀ n ≥ k, ((B n:ℝ)+2)/B n ≤ (2:ℝ)^ξ) :
    (lengthLaw B hB).Density (1-ξ) (2*3^(k+1)) := by
  intro v h j hj
  refine (factor_growth (h.step hj) hξ hlo).trans ?_
  rw [show 1-(1-ξ) = ξ by ring]
  have h₂ : ((2:ℝ)^ξ)^(v.level+1) ≤ 4 * ((v.p.den:ℝ)^2)^ξ := by
    have hu : ((2:ℝ)^(v.level+1)) ≤ 4 * (v.p.den:ℝ)^2 := by
      rw [pow_succ]
      have he : (2:ℝ)^v.level ≤ 2*(v.p.den:ℝ)^2 := by exact_mod_cast h.exp_lower
      linarith
    rw [← Real.rpow_mul_natCast (by norm_num),mul_comm ξ,Real.rpow_natCast_mul (by norm_num)]
    refine (Real.rpow_le_rpow (by positivity) hu hξ).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hξ').trans
      (Real.rpow_one _).le
  have h₁ : (3:ℝ)^(min (v.level+1) k) ≤ 3^k :=
    pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
  apply mul_le_mul_of_nonneg_right _ (by unfold width; positivity)
  change 3^(min (v.level+1) k) * ((2:ℝ)^ξ)^(v.level+1) ≤ _
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_
  rw [pow_succ (3:ℝ) k]
  nlinarith [show 0 ≤ (3:ℝ)^k * ((v.p.den:ℝ)^2)^ξ by positivity]

end BeyondBox.DigitPath
