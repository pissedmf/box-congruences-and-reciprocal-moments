module

public import BeyondBox.UniformLittlewood.Base
public import BeyondBox.Vendor.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith

/-!
# C10. A geometric sum on the unit circle
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

section Kernel

open Real
open scoped ComplexConjugate

def phase (t : ℝ) : ℂ := Real.fourierChar t

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Circle.norm_coe _

theorem phase_add (t u : ℝ) : phase (t+u) = phase t * phase u := by
  rw [phase,phase,phase, ← Circle.coe_mul,← AddChar.map_add_eq_mul]

theorem phase_neg (t : ℝ) : phase (-t) = conj (phase t) := by
  rw [phase,phase,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

theorem phase_sub (t u : ℝ) : phase (t-u) = phase t * conj (phase u) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

theorem phase_nat_mul (t : ℝ) (i : ℕ) : phase (i * t) = phase t ^ i := by
  rw [phase,phase,← Circle.coe_pow,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]

theorem phase_int (i : ℤ) : phase i = 1 := by
  rw [phase,Real.fourierChar_apply,
    show (↑(2 * π * (i:ℝ)) : ℂ) * Complex.I = i * (2 * π * Complex.I)
      by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

def remOne (t : ℝ) := t - round t

theorem norm_remOne (t : ℝ) : ‖(t:UnitAddCircle)‖ = |remOne t| :=
  UnitAddCircle.norm_eq

theorem chord_lower (t : ℝ) : 4 * |remOne t| ≤ ‖phase t - 1‖ := by
  have he : phase t = phase (remOne t) := by
    rw [remOne,phase_sub,phase_int,map_one,mul_one]
  have hs : |π * remOne t| ≤ π/2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    unfold remOne
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round t) pi_pos.le]
  have hc := Real.mul_abs_le_abs_sin hs
  rw [abs_mul,abs_of_pos pi_pos,← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at hc
  have he' : ‖phase t - 1‖ = 2 * |sin (π*remOne t)| := by
    rw [he,phase,Real.fourierChar_apply,mul_comm (↑(2*π*remOne t) : ℂ),
      Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos two_pos,
      show 2*π*remOne t/2 = π*remOne t by ring]
  rw [he']
  linarith

def kernel (N : ℕ) (t : ℝ) := ‖∑ a ∈ range N, phase (a * t)‖

theorem kernel_trivial (N : ℕ) (t : ℝ) : kernel N t ≤ N := by
  unfold kernel
  refine (norm_sum_le _ _).trans ?_
  simp [phase_norm]

theorem kernel_decay (N : ℕ) (t : ℝ) : kernel N t * |remOne t| ≤ 1 := by
  have he : kernel N t * ‖phase t - 1‖ ≤ 2 := by
    unfold kernel
    simp only [phase_nat_mul]
    rw [← norm_mul,geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, phase_norm,one_pow,norm_one]
    norm_num
  have hk : 0 ≤ kernel N t := norm_nonneg _
  linarith [mul_le_mul_of_nonneg_left (chord_lower t) hk]

def bin (W t : ℝ) : ℕ := ⌊W * |remOne t|⌋₊

theorem kernel_bound {N : ℕ} {W : ℝ} (hW : 0 < W) (hN : (N:ℝ) ≤ 2*W) (t : ℝ) :
    kernel N t ≤ (2*W) * (1/(1+(bin W t:ℝ))) := by
  by_cases h : bin W t = 0
  · simpa [h] using (kernel_trivial N t).trans hN
  have h₀ : 1 ≤ (bin W t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have h₁ : (bin W t:ℝ) ≤ W*|remOne t| := Nat.floor_le (by positivity)
  have hk : 0 ≤ kernel N t := norm_nonneg _
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (kernel_decay N t) hW.le
  linarith [mul_le_mul_of_nonneg_left h₁ hk,mul_le_mul_of_nonneg_left h₀ hk]

end Kernel

section Buckets

open Real

abbrev Key := ℕ × Bool × ℕ

def key (B W x y : ℝ) (m : ℕ) : Key :=
  (⌊m/B⌋₊,decide (0 ≤ remOne (m*x-y)),bin W (m*x-y))

def keys (B W Y : ℝ) : Finset Key :=
  range (⌊Y/B⌋₊+1) ×ˢ (univ ×ˢ range (⌊W⌋₊+1))

variable {B W x y Y : ℝ} {m n : ℕ}

theorem key_mem (hB : 0 < B) (hW : 0 < W) (hm : (m:ℝ) ≤ Y) :
    key B W x y m ∈ keys B W Y := by
  simp only [key,keys,mem_product,mem_range,mem_univ,true_and,Nat.lt_succ_iff]
  refine ⟨Nat.floor_mono (div_le_div_of_nonneg_right hm hB.le),Nat.floor_mono ?_⟩
  exact mul_le_of_le_one_right hW.le ((abs_sub_round _).trans (by norm_num))

private lemma bin_close {t u : ℝ} (hW : 0 < W)
    (hs : decide (0 ≤ remOne t) = decide (0 ≤ remOne u)) (hb : bin W t = bin W u) :
    ‖((t-u:ℝ):UnitAddCircle)‖ < 1/W := by
  have he : |remOne t-remOne u| = abs (|remOne t| - |remOne u|) := by
    have hh : 0 ≤ remOne t ↔ 0 ≤ remOne u := by simpa using hs
    by_cases h : 0 ≤ remOne t
    · rw [abs_of_nonneg h, abs_of_nonneg (hh.mp h)]
    · rw [abs_of_neg (lt_of_not_ge h),abs_of_neg (lt_of_not_ge (mt hh.mpr h))]
      rw [neg_sub_neg,abs_sub_comm]
  rw [UnitAddCircle.norm_eq]
  refine (round_le _ (round t - round u)).trans_lt ?_
  rw [Int.cast_sub,show t-u-((round t:ℝ)-round u) = remOne t-remOne u by unfold remOne; ring,
    he,lt_div_iff₀ hW,mul_comm,← abs_of_pos hW,← abs_mul,mul_sub,abs_lt]
  have hl (w : ℝ) : (bin W w:ℝ) ≤ W*|remOne w| := Nat.floor_le (by positivity)
  have hu (w : ℝ) : W*|remOne w| < (bin W w:ℝ)+1 := Nat.lt_floor_add_one _
  have ht := hl t
  have ht' := hu t
  rw [hb] at ht ht'
  constructor <;> linarith [hl u,hu u]

/-- Two products in the same short interval and the same signed phase bin coincide. -/
theorem key_unique (hB : 0 < B) (hW : 0 < W)
    (hgap : ∀ k : ℕ, 0 < k → (k:ℝ) < B → 1/W ≤ ‖((k*x:ℝ):UnitAddCircle)‖)
    (he : key B W x y m = key B W x y n) : m = n := by
  have hl {a b : ℕ} (hab : key B W x y a = key B W x y b) : a ≤ b := by
    by_contra! hba
    simp only [key,Prod.mk.injEq] at hab
    have hh : (a:ℝ)/B < ⌊(b:ℝ)/B⌋₊ + 1 := by rw [← hab.1]; exact Nat.lt_floor_add_one _
    have hf : (⌊(b:ℝ)/B⌋₊:ℝ) ≤ b/B := Nat.floor_le (by positivity)
    have hk : ((a-b:ℕ):ℝ) < B := by
      rw [Nat.cast_sub hba.le,← div_lt_one hB,sub_div]
      linarith
    have hs := bin_close hW hab.2.1 hab.2.2
    rw [sub_sub_sub_cancel_right,← sub_mul,← Nat.cast_sub hba.le] at hs
    exact hs.not_ge (hgap (a-b) (by omega) hk)
  exact le_antisymm (hl he) (hl he.symm)

theorem finiteType_gap {τ c X : ℝ} (hX : 1 ≤ X) (hτ : 1 ≤ τ) (hc : 0 < c)
    (hx : ∀ k : ℕ, 0 < k → c/(k:ℝ)^τ ≤ ‖((k*x:ℝ):UnitAddCircle)‖)
    (k : ℕ) (hk : 0 < k) (hb : (k:ℝ) < X^(1/τ)) :
    1/(X/c) ≤ ‖((k*x:ℝ):UnitAddCircle)‖ := by
  have hX' := zero_lt_one.trans_le hX
  have hτ' := zero_lt_one.trans_le hτ
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg _) hb.le hτ'.le
  rw [← Real.rpow_mul hX'.le,one_div,inv_mul_cancel₀ hτ'.ne', Real.rpow_one] at hh
  rw [div_div_eq_mul_div,one_mul]
  exact (div_le_div_of_nonneg_left hc.le (by positivity) hh).trans (hx k hk)

end Buckets

end BeyondBox.UniformLittlewood
