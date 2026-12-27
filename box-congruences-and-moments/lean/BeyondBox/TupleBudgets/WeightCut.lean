module

public import BeyondBox.TupleBudgets.Cut

/-!
# The Euler cutoff grows as a fixed power of the logarithm
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

def weightCut (L R : ℝ) : ℕ := ⌈L^(R+4)⌉₊

structure WeightScale (s : ℤ) (k : ℕ) (L R η : ℝ) : Prop where
  large : 2 ≤ L
  enough : 12*(k:ℝ) + 6 ≤ L
  reserve : log (weightCut L R) ≤ L^η
  positive : 0 < weightCut L R
  shift : s.natAbs ≤ weightCut L R
  mertens : mertensProduct (weightCut L R) ≤ L
  error : 2 * (depth L:ℝ) + 10 * (k:ℝ) + 4 ≤ weightCut L R * L ^ (-((R+1)+1))
  rate : L ^ (-((R+1)+1)) ≤ 1/2

private theorem depth_bound {L : ℝ} (h : 1 ≤ L) :
    (depth L:ℝ) ≤ (4/log 2+1)*L := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hp := zero_lt_one.trans_le h
  have he : (depth L:ℝ) < 4*L/log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [mul_div_right_comm] at he
  linarith

theorem weight_scale_eventually (P : ProductInput) (s : ℤ) (k : ℕ)
    {R η : ℝ} (hr : 0 ≤ R) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, WeightScale s k L R η := by
  let C := 2*(4/log 2+1) + 10*(k:ℝ) + 4
  have hc := P.positive
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (12*(k:ℝ)+6),
    eventually_ge_atTop C, eventually_ge_atTop (s.natAbs:ℝ),
    tendsto_log_atTop.eventually_ge_atTop P.threshold,
    tendsto_log_atTop.eventually_ge_atTop 1,
    log_small hη (R+5) (by norm_num : (0:ℝ)<1),
    log_small (by norm_num : (0:ℝ)<1) (R+5) (show 0 < P.C/2 by positivity)]
    with L hL hk hC hs ht hl h₀ h₁
  have hp : 0 < L := by linarith
  have h₂ : 1 ≤ L := by linarith
  have hw : L^(R+4) ≤ (weightCut L R:ℝ) := Nat.le_ceil _
  have hb : L ≤ (weightCut L R:ℝ) :=
    (Real.self_le_rpow_of_one_le h₂ (by linarith : 1 ≤ R+4)).trans hw
  have hw₀ : 0 < weightCut L R := by exact_mod_cast hp.trans_le hb
  have hx : weightCut L R = logCut ((R+4) * log L) := by
    rw [weightCut,Real.rpow_def_of_pos hp,mul_comm]
    rfl
  have hu : log (weightCut L R) ≤ (R+5) * log L := by
    rw [hx]
    have ht' := (logCut_bounds (show 0 ≤ (R+4) * log L from
      mul_nonneg (by linarith) (by linarith))).2
    linarith
  rw [one_mul] at h₀
  refine ⟨hL,hk,hu.trans h₀,hw₀,by exact_mod_cast hs.trans hb,?_,?_,?_⟩
  · refine (P.mertens hw₀ (ht.trans (log_le_log hp hb))).trans ?_
    rw [div_le_iff₀ hc]
    rw [Real.rpow_one] at h₁
    linarith
  · have h₃ := mul_le_mul_of_nonneg_right hw
      (Real.rpow_nonneg hp.le (-((R+1)+1)))
    rw [← Real.rpow_add hp,show R+4 + -((R+1)+1) = (2:ℕ) by push_cast; ring,
      Real.rpow_natCast,pow_two] at h₃
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hC hp.le).trans h₃)
    unfold C
    linarith [depth_bound h₂,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k)]
  · rw [Real.rpow_neg hp.le,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (hL.trans (Real.self_le_rpow_of_one_le h₂ (by linarith)))

theorem WeightScale.tail {s : ℤ} {k : ℕ} {L R η x : ℝ} (g : WeightScale s k L R η)
    (h : x ≤ 10 * (k:ℝ) + 4) :
    eulerError (weightCut L R) (depth L) x ≤ 1/2 := by
  refine le_trans ?_ g.rate
  rw [eulerError,div_le_iff₀ (by exact_mod_cast g.positive : (0:ℝ)<weightCut L R),mul_comm (L ^ _)]
  exact le_trans (by linarith) g.error

end BeyondBox.TupleBudgets
