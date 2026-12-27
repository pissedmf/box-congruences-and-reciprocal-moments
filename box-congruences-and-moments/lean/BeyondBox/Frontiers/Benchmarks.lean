module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Numerical tests for the proposed field count
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.Frontiers

open scoped Topology


/-- The formal powers before control of the sieve and repetitions. -/
theorem formal_scales {H κ : ℝ} (hp : 0 < H) (hk : κ < 9/2) :
    H^5 * H^κ * H^(-2*κ) = H^(5-κ) ∧
    H^9 / (H^κ)^2 = H^(9-2*κ) ∧
    (H^(9-2*κ))^((5-κ)/(9-2*κ)) = H^(5-κ) ∧
    ((H^(9-2*κ))^30)^(((5-κ)/(9-2*κ))/30) = H^(5-κ) := by
  have he : 0 < 9-2*κ := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · rw [← rpow_natCast H 5,← rpow_add hp,← rpow_add hp]
    congr 1
    norm_num
    ring
  · rw [← rpow_natCast H 9,← rpow_mul_natCast hp.le,← rpow_sub hp]
    congr 1
    norm_num
    ring
  · rw [← rpow_mul hp.le,mul_div_cancel₀ _ he.ne']
  rw [← rpow_mul_natCast hp.le,← rpow_mul hp.le]
  congr 1
  norm_num
  field_simp

theorem benchmark_first :
    2*(8/5:ℝ)-3 = 1/5 ∧ (1/5:ℝ)-1/8 = 3/40 ∧ (1/8:ℝ) < 1/5 ∧
    ((5-8/5)/(9-2*(8/5)):ℝ) = 17/29 ∧
    ((5-8/5)/(9-2*(8/5))/30:ℝ) = 17/870 := by norm_num

/-- The strict margin in the repetition argument. -/
theorem copies_iff (κ : ℝ) : (∃ s : ℕ, 10 < (2-κ)*s) ↔ κ < 2 := by
  constructor
  · rintro ⟨s,hs⟩
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Nat.cast_nonneg (α:=ℝ) s)
    linarith
  intro hk
  obtain ⟨s,hs⟩ := exists_nat_gt (10/(2-κ))
  exact ⟨s,by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hk)).mp hs⟩

theorem copies_grow (L : ℕ) :
    ∀ᶠ κ : ℝ in 𝓝[<] (2:ℝ), ∀ s : ℕ, 10 < (2-κ)*s → L < s := by
  have hp : (0:ℝ) < L+1 := by positivity
  have hh : (2:ℝ)-10/(L+1) < 2 := sub_lt_self _ (by positivity)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hh)] with κ hk
  intro s hs
  by_contra! h
  have hl : (s:ℝ) ≤ L := by exact_mod_cast h
  have hd : (2-κ)*((L:ℝ)+1) < 10 := (lt_div_iff₀ hp).mp (by linarith)
  by_cases he : 0 < 2-κ
  · linarith [mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ L+1 by linarith) he.le]
  linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt he) (Nat.cast_nonneg (α:=ℝ) s)]

theorem benchmark_distant :
    (5-(4:ℝ)) = 1 ∧ (9-2*(4:ℝ)) = 1 ∧
    ((5-4)/(9-2*4):ℝ) = 1 ∧ ((5-4)/(9-2*4)/30:ℝ) = 1/30 := by norm_num

end BeyondBox.Frontiers
