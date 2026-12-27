module

public import BeyondBox.MovingSupports.Interface
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The auxiliary prime window
-/

@[expose] public section


noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.MovingSupports

def primesTo (x : ℝ) : Finset ℕ := (range (⌊x⌋₊ + 1)).filter Nat.Prime

def weight (p : ℕ) : ℝ := log p / p

theorem mem_primesTo {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ primesTo x ↔ Nat.Prime p ∧ (p : ℝ) ≤ x := by
  simp only [primesTo,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hx,and_comm]

theorem weight_nn {p : ℕ} (hp : Nat.Prime p) : 0 ≤ weight p :=
  div_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg _)

def window (X a b : ℝ) := primesTo (X ^ b) \ primesTo (X ^ a)

theorem mem_window {X a b : ℝ} (hX : 0 ≤ X) {p : ℕ} :
    p ∈ window X a b ↔ p.Prime ∧ X ^ a < (p : ℝ) ∧ (p : ℝ) ≤ X ^ b := by
  rw [window,Finset.mem_sdiff,mem_primesTo (rpow_nonneg hX _),mem_primesTo (rpow_nonneg hX _)]
  constructor
  · rintro ⟨⟨hp,hb⟩,h⟩
    exact ⟨hp,lt_of_not_ge fun he ↦ h ⟨hp,he⟩,hb⟩
  rintro ⟨hp,ha,hb⟩
  exact ⟨⟨hp,hb⟩,fun h ↦ ha.not_ge h.2⟩

variable {X : ℕ → ℝ} {a b : ℝ}

/-- The lower endpoint eventually exceeds any fixed cutoff, while the
upper endpoint is negligible compared to a strictly larger growth power. -/
theorem growth_window {A : ℕ → ℝ} {γ c : ℝ} (hx : Tendsto X atTop atTop)
    (ha : 0 < a) (hg : b < γ) (hc : 0 < c) (hA : ∀ᶠ i in atTop, c * X i ^ γ ≤ A i)
    (K T : ℝ) : ∀ᶠ i in atTop, ∀ p ∈ window (X i) a b,
      T < (p : ℝ) ∧ K * p ≤ A i := by
  filter_upwards [hx.eventually_gt_atTop 0, hA,
    ((tendsto_rpow_atTop ha).comp hx).eventually_ge_atTop T,
    ((tendsto_rpow_atTop (sub_pos.mpr hg)).comp hx).eventually_ge_atTop (K / c)]
    with i hi hi' hl hu p hp
  obtain ⟨_,hp',hp''⟩ := (mem_window hi.le).mp hp
  have hh : K ≤ c * X i ^ (γ-b) := (div_le_iff₀' hc).mp hu
  refine ⟨lt_of_le_of_lt hl hp',?_⟩
  calc
    _ ≤ c * X i ^ (γ-b) * p := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ c * X i ^ (γ-b) * X i ^ b := mul_le_mul_of_nonneg_left hp'' (by positivity)
    _ = c * X i ^ γ := by rw [mul_assoc,← rpow_add hi,sub_add_cancel]
    _ ≤ _ := hi'

end BeyondBox.MovingSupports

end
