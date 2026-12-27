module

public import BeyondBox.SquareTail.Primes
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Parameter choices and the power margin in the product comparison
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open Filter Real

variable {H κ γ t δ σ C B : ℝ}

def rate (κ γ δ : ℝ) := min 1 (min ((4-κ-γ)/30) (δ/126))

theorem saving (hk : κ+γ < 4) (hδ : 0 < δ) :
    0 < rate κ γ δ ∧ rate κ γ δ ≤ 1 ∧
      30*rate κ γ δ ≤ 4-κ-γ ∧ 63*rate κ γ δ < δ := by
  have ht : 0 < rate κ γ δ := lt_min zero_lt_one (lt_min (by linarith) (by linarith))
  have hu : rate κ γ δ ≤ min ((4-κ-γ)/30) (δ/126) := min_le_right _ _
  exact ⟨ht,min_le_left _ _,by linarith [(le_min_iff.mp hu).1],
    by linarith [(le_min_iff.mp hu).2]⟩

theorem slots (κ : ℝ) (h : 63*t < δ) :
    ∃ r : ℕ, ((r+2:ℕ):ℝ) * (5-κ-δ) + δ/4 < (r:ℝ)*(5-κ-63*t) := by
  obtain ⟨r,hr⟩ := exists_nat_gt ((2*(5-κ-δ)+δ/4)/(δ-63*t))
  refine ⟨r,?_⟩
  rw [div_lt_iff₀ (by linarith)] at hr
  push_cast
  linarith

theorem margin (h : 30*t ≤ 4-κ-γ) (hH : 1 ≤ H) :
    (H^t)^27 * (H*H^t) * (H^γ*H^t) ≤ H^(5-κ-t) := by
  have h₀ : 0 < H := by linarith
  have he : H * H^t = H^(1+t) := by rw [rpow_add h₀, rpow_one]
  rw [he, ← rpow_mul_natCast h₀.le, ← rpow_add h₀, ← rpow_add h₀, ← rpow_add h₀]
  apply rpow_le_rpow_of_exponent_le hH
  push_cast
  linarith

theorem levels (ht : 0 < t) (κ : ℝ) :
    ∃ N : ℕ, ∀ H : ℝ, 1 ≤ H → H^κ*H^t ≤ (H^t)^N := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((κ+t)/t)
  refine ⟨N,?_⟩
  intro H hH
  have h₀ : 0 < H := by linarith
  rw [← rpow_add h₀,← rpow_mul_natCast h₀.le, mul_comm t]
  exact rpow_le_rpow_of_exponent_le hH ((div_lt_iff₀ ht).mp hN).le

theorem log_small (ht : 0 < t) : ∀ᶠ H : ℝ in atTop, 20 * log H ≤ H^t := by
  filter_upwards [(isLittleO_log_rpow_atTop ht).bound (show (0:ℝ) < 1/20 by norm_num),
    eventually_ge_atTop (1:ℝ)] with H h hH
  have h₀ : 0 < H := by linarith
  change ‖log H‖ ≤ 1/20 * ‖H^t‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hH),
    abs_of_pos (rpow_pos_of_pos h₀ _)] at h
  linarith

theorem controls (hκ : κ < 3) (ht : t ≤ 1) (hC : 1 ≤ C) (hH : 16 ≤ H)
    (hc : 2*C ≤ H) (hlog : 20*log H ≤ H^t) :
    log (2*C) + 10*log H ≤ H^t ∧ log (16*(H^κ*H^t)) ≤ H^t := by
  have h₀ : 0 < H := by linarith
  have hl := log_nonneg (by linarith : 1 ≤ H)
  constructor
  · linarith [log_le_log (by linarith : 0 < 2*C) hc]
  · rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
      log_rpow h₀,log_rpow h₀]
    linarith [log_le_log (by norm_num : (0:ℝ) < 16) hH,
      mul_le_mul_of_nonneg_right hκ.le hl, mul_le_mul_of_nonneg_right ht hl]

theorem size_to_logs {p q l : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : l.Prime)
    (hH : 0 < H) (h : H^(5-κ-t) ≤ (p:ℝ)*q*l*(H^t)^62) :
    (5-κ-63*t) * log H ≤ log p + log q + log l := by
  have p' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have q' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have l' : 0 < (l:ℝ) := by exact_mod_cast hl.pos
  have ht := log_le_log (by positivity) h
  rw [log_rpow hH, log_mul (by positivity) (by positivity), log_mul (by positivity)
    (by positivity),log_mul (by positivity) (by positivity),log_pow,log_rpow hH] at ht
  push_cast at ht
  linarith

theorem incompatible {r : ℕ}
    (h : ((r+2:ℕ):ℝ) * (5-κ-δ) + δ/4 < (r:ℝ)*(5-κ-63*t)) (B : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ L : ℝ, (5-κ-63*t)*log H ≤ L →
      ¬ (r:ℝ)*L ≤ ((r+2:ℕ):ℝ) * (5-κ-δ) * log H + δ/4 * log H + B := by
  let gap := (r:ℝ)*(5-κ-63*t) - (((r+2:ℕ):ℝ) * (5-κ-δ) + δ/4)
  have hgap : 0 < gap := sub_pos.mpr h
  filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop (B/gap))] with H hH L hL
  have he := (div_lt_iff₀ hgap).mp hH
  dsimp [gap] at he
  linarith only [he,mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) r)]

/-- An error estimate relative only to the full box can lose the whole
sparse count. This is a separation of scales, independent of the sieve. -/
theorem full_box_not_enough (hκ : 0 < κ) :
    ((fun H : ℝ => H^(5-κ)) =o[atTop] (fun H => H^(5:ℝ))) ∧
    ¬ ((fun H : ℝ => H^(5-κ)) =o[atTop] (fun H => H^(5-κ) / (log H)^3)) := by
  constructor
  · refine Asymptotics.isLittleO_iff.mpr ?_
    intro c hc
    filter_upwards [(tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop (1/c)),
      eventually_gt_atTop (0:ℝ)] with H h hH
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hH _),
      abs_of_pos (rpow_pos_of_pos hH _)]
    calc
      _ ≤ H^(5-κ) * (H^κ*c) := le_mul_of_one_le_right (by positivity) ((div_le_iff₀ hc).mp h)
      _ = _ := by rw [← mul_assoc,← rpow_add hH,sub_add_cancel,mul_comm]
  · intro ho
    obtain ⟨H,h,hH,hlog⟩ := ((ho.bound (show (0:ℝ) < 1/2 by norm_num)).and
      ((eventually_gt_atTop (0:ℝ)).and
        (tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))))).exists
    change ‖H^(5-κ)‖ ≤ 1/2 * ‖H^(5-κ) / (log H)^3‖ at h
    have hp := rpow_pos_of_pos hH (5-κ)
    have hl : 1 ≤ (log H)^3 := one_le_pow₀ hlog
    have hl' : 0 < (log H)^3 := zero_lt_one.trans_le hl
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos (div_pos hp hl')] at h
    linarith [div_le_self hp.le hl]

end BeyondBox.SquareTail
