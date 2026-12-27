module

public import BeyondBox.GranvilleTwists.Discriminant

/-!
# Ordering by discriminant and absorbing the exceptional fields
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {u v : ℝ → ℝ} {a c d : ℝ}

theorem MainTerm.add (h : MainTerm u c a) (k : MainTerm v d a) :
    MainTerm (fun X ↦ u X + v X) (c+d) a := by
  obtain ⟨α,C,hα,hC,h⟩ := h
  obtain ⟨β,D,hβ,hD,k⟩ := k
  refine ⟨min α β,C+D,lt_min hα hβ,add_pos hC hD,?_⟩
  filter_upwards [h,k,eventually_ge_atTop (1:ℝ)] with X hu hv hx
  rw [add_mul,add_mul,add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add (hu.trans ?_) (hv.trans ?_))
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
      (sub_le_sub_left (min_le_left α β) _)) hC.le
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
      (sub_le_sub_left (min_le_right α β) _)) hD.le

theorem MainTerm.quarter (h : MainTerm u c a) :
    MainTerm (fun X ↦ u (X/4)) ((4:ℝ)^(-a)*c) a := by
  obtain ⟨β,C,hβ,hC,h⟩ := h
  obtain ⟨T,h⟩ := eventually_atTop.1 h
  refine ⟨β,C/((4:ℝ)^(a-β)),hβ,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4*T),eventually_ge_atTop (0:ℝ)] with X hX hx
  have hh := h (X/4) (by linarith)
  rw [Real.div_rpow hx (by norm_num : (0:ℝ) ≤ 4),
      Real.div_rpow hx (by norm_num : (0:ℝ) ≤ 4)] at hh
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
  rw [show (4^a)⁻¹ * c * X^a = c * (X^a / 4^a) by ring,
    show C / 4^(a-β) * X^(a-β) = C * (X^(a-β) / 4^(a-β)) by ring]
  exact hh

theorem MainTerm.perturb (h : MainTerm v c a) (ha : 0 < a)
    (he : ∃ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      |u X - v X| ≤ C*(1+Real.log X)^r) : MainTerm u c a := by
  obtain ⟨r,C,hC,hb⟩ := he
  obtain ⟨K,hK,hk⟩ := log_power r (show 0 < a/2 by positivity)
  have hg : MainTerm (fun X ↦ u X - v X) 0 a := by
    refine ⟨a/2,C*K,by positivity,mul_pos hC hK,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
    rw [zero_mul, sub_zero, show a-a/2=a/2 by ring, mul_assoc]
    exact (hb _ hX).trans (mul_le_mul_of_nonneg_left (hk _ hX) hC.le)
  simpa only [zero_add, sub_add_cancel] using hg.add h

theorem fields_transfer {U V E : Set ℤ} (h : MainTerm (fields V) c a) (ha : 0 < a)
    (he : CountBound logRate boundedBy E) (hu : U ⊆ V ∪ E) (hv : V ⊆ U ∪ E) :
    MainTerm (fields U) c a := by
  obtain ⟨r,C,hC,hb⟩ := fields_upper he
  refine h.perturb ha ⟨r,C,hC,fun X hX ↦ ?_⟩
  refine le_trans (abs_le.mpr ?_) (hb X hX)
  constructor
  · linarith only [fields_union_le hv X]
  · linarith only [fields_union_le hu X]

theorem fields_main {U : Set ℤ}
    (h : MainTerm (count (· ∈ U) (fun d ↦ d ≡ 1 [ZMOD 4])) c a)
    (k : MainTerm (count (· ∈ U) (fun d ↦ ¬ d ≡ 1 [ZMOD 4])) d a) :
    MainTerm (fields U) (c+(4:ℝ)^(-a)*d) a := by
  rw [funext (fields_split U)]
  exact h.add k.quarter

theorem coefficient_positive (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 0 < c+d) (a : ℝ) :
    0 < c+(4:ℝ)^(-a)*d := by
  rcases hd.eq_or_lt with h | h
  · rw [← h, mul_zero, add_zero]
    simpa [← h] using hs
  · exact add_pos_of_nonneg_of_pos hc (mul_pos (by positivity) h)

end BeyondBox.GranvilleTwists
