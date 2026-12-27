module

public import BeyondBox.SignedTest.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lower linear sieve at the quarter-power cutoff
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open SparseSieve Real Filter

/-- For the cutoff `Y^(1/4)` choose level `Y^(3/4)`, giving parameter
three in the first branch of the lower linear sieve. -/
theorem list_lower (hl : LowerSieve) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ Y : ℝ in atTop, ∀ {ι : Type} (s : Finset ι) (Q : ι → ℕ),
      (∀ i ∈ s, 0 < Q i) →
      κ*Y/log Y ≤ ((sift s Q (Y^((1:ℝ)/4))).card:ℝ) +
        cost s Q Y (Y^((3:ℝ)/4)) 1 := by
  have hk := log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨Z,hZ⟩ := hl (log 2/2) (by positivity)
  refine ⟨4/3*log 2,by positivity,?_⟩
  have hθ : 0 < (1:ℝ)/4 := by norm_num
  filter_upwards [(tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop Z),
    eventually_gt_atTop (1:ℝ)] with Y hY' hY
  intro ι s Q hQ
  have hY₀ : 0 < Y := by linarith
  have hYl := log_pos hY
  have hh : log (Y^((3:ℝ)/4))/log (Y^((1:ℝ)/4)) = 3 := by
    rw [log_rpow hY₀,log_rpow hY₀]
    field_simp
  have h := hZ s Q Y (Y^((3:ℝ)/4)) (Y^((1:ℝ)/4)) 1 hQ hY₀.le hY'
    (one_lt_rpow hY hθ) (by rw [hh]; norm_num) (by rw [hh]; norm_num)
    (one_lt_rpow hY (by norm_num)) Nat.one_pos (rough_one _)
  rw [hh,show (3:ℝ)-1 = 2 by norm_num,log_rpow hY₀] at h
  have hmain : 4/3*log 2*Y/log Y =
      Y*2/(3/4*log Y)*(log 2-log 2/2) := by field_simp; norm_num
  linarith only [h,hmain]

end BeyondBox.SignedTest
