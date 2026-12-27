module

public import BeyondBox.ApproxPath.Powers
public import BeyondBox.DigitPath.Growth

/-!
# Exponential growth and first denominators on continued-fraction paths
-/

@[expose] public section

noncomputable section

open Finset Filter Real BeyondBox.DigitPath
open scoped Classical

namespace BeyondBox.ApproxPath

/-- Every positive integer multiple stays a power-law distance away from every integer. -/
def ExponentTwo (α : ℝ) : Prop :=
  Irrational α ∧ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ q : ℕ, 0 < q → ∀ a : ℤ, c*(q:ℝ)^(-1-ε) ≤ |q*α-a|

def Denominators (α : ℝ) : Prop :=
  ∀ d ε : ℝ, 0 < d → 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ r : ℚ,
    4*(N:ℝ)^d ≤ r.den ∧ (r.den:ℝ) ≤ (N:ℝ)^(d+ε) ∧
    |α-(r:ℝ)| ≤ 1/(r.den:ℝ)^2

variable {A : Law} {f : ℕ → ℕ} {N : ℕ} {d ε : ℝ}

theorem den_exp (h : A.Valid f) (n : ℕ) : 2^n ≤ 2*(rat f n).den^2 := by
  rw [h.den]
  have hh : 2^n ≤ (cf f n).den * ((cf f n).den + (cf f n).last) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [pow_succ',cf]
      exact (Nat.mul_le_mul_left _ ih).trans (advance_power _ (mem_Icc.mp (h n)).1)
  exact hh.trans (by nlinarith [Nat.mul_le_mul_left (cf f n).den (cf_sound h n).last])

def firstCost (d ε : ℝ) := 4*(10+2*d/(ε*Real.log 2))

theorem firstCost_pos (hd : 0 < d) (he : 0 < ε) : 0 < firstCost d ε := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold firstCost
  positivity

theorem first_den (h : A.Valid f) (hcap : ∀ n, A.B n ≤ n+4)
    (hn : 0 < N) (hd : 0 < d) (he : 0 < ε) :
    ∃ n : ℕ, 4*(N:ℝ)^d ≤ (rat f n).den ∧
      ((rat f n).den:ℝ) ≤ firstCost d ε*(N:ℝ)^(d+ε) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  have hs := Real.one_le_rpow hn' hd.le
  have hu := Real.one_le_rpow hn' he.le
  obtain ⟨n,hl,hm⟩ := h.first (show 1 < 4*(N:ℝ)^d by linarith)
  refine ⟨n+1,hm,?_⟩
  have hk : (2:ℝ)^n ≤ 2*(4*(N:ℝ)^d)^2 := by
    refine (show (2:ℝ)^n ≤ 2*((rat f n).den:ℝ)^2 by exact_mod_cast den_exp h n).trans ?_
    gcongr
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hi := Real.log_le_log (by positivity) hk
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      Real.log_mul (by norm_num) (by positivity),Real.log_rpow hp,
      show Real.log 4 = 2*Real.log 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num] at hi
  push_cast at hi
  have hi' : (n:ℝ) + 5 ≤ (10+2*d/(ε*Real.log 2))*(N:ℝ)^ε := by
    apply le_of_mul_le_mul_right _ hl2
    rw [add_mul 10,add_mul (10*(N:ℝ)^ε) _ (Real.log 2),show 2*d/(ε*Real.log 2)*(N:ℝ)^ε*Real.log 2 =
      2*d*((N:ℝ)^ε/ε) by field_simp]
    linarith only [hi,mul_le_mul_of_nonneg_right hu hl2.le,
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hp.le he) (show 0 ≤ d by positivity)]
  have hb : ((A.B n:ℝ)+1) ≤ n+5 := by exact_mod_cast (show A.B n+1 ≤ n+5 by
    have := hcap n
    omega)
  calc
    _ ≤ ((A.B n:ℝ)+1)*((rat f n).den:ℝ) := by exact_mod_cast h.den_upper n
    _ ≤ ((10+2*d/(ε*Real.log 2))*(N:ℝ)^ε)*(4*(N:ℝ)^d) :=
      mul_le_mul (hb.trans hi') hl.le (by positivity) (by positivity)
    _ = _ := by rw [firstCost,Real.rpow_add hp]; ring

theorem exponent_two (h : A.Valid f) (hcap : ∀ n, A.B n ≤ n+4) :
    ExponentTwo (value f) := by
  refine ⟨h.irrational,?_⟩
  intro ε he
  have hc := firstCost_pos zero_lt_one he
  refine ⟨1/(2*firstCost 1 ε),by positivity,?_⟩
  intro q hq b
  obtain ⟨n,hl,hu⟩ := first_den h hcap hq zero_lt_one he
  rw [Real.rpow_one] at hl
  have hh : 2*q ≤ (rat f n).den := by
    exact_mod_cast (show 2*(q:ℝ) ≤ (rat f n).den by linarith [Nat.cast_nonneg (α:=ℝ) q])
  have hb := (h.avoid hq b hh).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [show -1-ε = -(1+ε) by ring,Real.rpow_neg (by positivity)]
  have hp : 0 < (q:ℝ)^(1+ε) := by positivity
  field_simp
  linarith only [hb]

theorem denominators (h : A.Valid f) (hcap : ∀ n, A.B n ≤ n+4) : Denominators (value f) := by
  intro d ε hd he
  filter_upwards [grow (A:=firstCost d (ε/2)) (show d+ε/2 < d+ε by linarith) zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with N hh hn
  obtain ⟨n,hl,hu⟩ := first_den h hcap hn hd (half_pos he)
  rw [one_mul] at hh
  exact ⟨rat f n,hl,hu.trans hh.le,h.approx n⟩

end BeyondBox.ApproxPath
