module

public import BeyondBox.PellGaps.Count
public import BeyondBox.PellGaps.Growth

/-!
# The asymptotic multiplicity constant along arbitrarily late stages
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Filter Real
open scoped Topology

theorem rate_of_counts {α η : ℝ} {x N : ℕ} (hη : 0 < η) (hx : 1 < x)
    (h₁ : η * logTwo N ≤ x) (h₂ : η * log x ≤ log (logTwo N))
    (h₃ : η * x ≤ primeCount x * log x)
    (h₄ : η * primeCount x * log 2 ≤ logTwo (multiplicity α N)) :
    rate α (η^4 * log 2) N := by
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have ht := log_pos hx'
  have hu : 0 < log 2 := log_pos (by norm_num)
  have hv := (mul_pos hη ht).trans_le h₂
  unfold rate
  rw [div_le_iff₀ hv]
  calc
    _ = (η^3 * log 2) * (η * logTwo N) := by ring
    _ ≤ (η^3 * log 2) * x := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = (η^2 * log 2) * (η * x) := by ring
    _ ≤ (η^2 * log 2) * (primeCount x * log x) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = (η * primeCount x * log 2) * (η * log x) := by ring
    _ ≤ (η * primeCount x * log 2) * log (logTwo N) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right h₄ hv.le

namespace Model
variable (G : Model)

/-- A finite choice satisfying the simultaneous approximation and multiplicity conclusions. -/
theorem late {η ρ : ℝ} (hη : 0 < η) (hη' : η < 1) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4)
    (M : ℕ) : ∃ N : ℕ, M ≤ N ∧ 2 ≤ N ∧ scaled G.Q.α N ≤ (1+ρ)*G.T ∧
      (G.T = (G.Q.m : ℝ) / G.Q.S → rate G.Q.α (η^4 * log 2) N) := by
  obtain ⟨b,hb,hB⟩ := G.blocks hρ
  have ht := G.q_tendsto hb
  have hE : ∀ᶠ _x : ℕ in atTop, ∃ N : ℕ, M ≤ N ∧ 2 ≤ N ∧ scaled G.Q.α N ≤ (1+ρ)*G.T ∧
      (G.T = (G.Q.m : ℝ) / G.Q.S → rate G.Q.α (η^4 * log 2) N) := by
    filter_upwards [hB,eventually_gt_atTop 1,ht.eventually (eventually_ge_atTop ((M : ℝ)^2)),
      ht.eventually (eventually_ge_atTop (4 * G.Q.A * G.T)),eventual_log_count hη',
      eventual_stage_range hb hη hη' G,log_primeProduct_asymptotic.eventually_const_lt hη']
      with x ⟨N,B⟩ hx hM hq hc hs hL
    have hk := stage_odd hb x
    have hN : M ≤ N := by
      have h₁ : (M : ℝ)^2 ≤ (N : ℝ)^2 := hM.trans B.lower
      have h₂ : (M : ℝ) ≤ N := by nlinarith [Nat.cast_nonneg (α := ℝ) M,Nat.cast_nonneg (α := ℝ) N]
      exact_mod_cast h₂
    refine ⟨N,hN,B.valid,G.scaled_le hk hρ B,fun he ↦ ?_⟩
    obtain ⟨h₁,h₂⟩ := hs _ _ _ hρ' B
    have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have h₃ := ((lt_div_iff₀ hx').mp hL).le.trans (log_primeProduct_le x)
    exact rate_of_counts hη hx h₁ h₂ h₃ (hc _ (G.many_minimizers hk hρ' B hq he))
  exact hE.exists.choose_spec

end Model
end BeyondBox.PellGaps
