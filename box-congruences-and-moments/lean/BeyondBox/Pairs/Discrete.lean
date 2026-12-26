module

public import BeyondBox.Pairs.Low

/-!
# The finite estimate is independent of the frequency mesh
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Octet

theorem Law.add {α : Type*} [Fintype α] (L : Law α) (f g : α → ℝ) :
    L.avg (fun i => f i + g i) = L.avg f + L.avg g := by
  simp only [Law.avg,mul_add,sum_add_distrib]

def sumConstant (C : ℝ) := 5*C + ∑ m : Block, majorant (depth m.val) C

theorem constant_nn {C : ℝ} (hC : 0 ≤ C) : 0 ≤ sumConstant C :=
  add_nonneg (by positivity)
    (sum_nonneg fun _ _ => zero_le_one.trans (majorant_ge _ _))

namespace Scale

variable (S : Scale) {R : Experiment BoxIndex} {s : Finset ℤ} {a : ℤ → ℂ} {C : ℝ}

theorem discrete (hR : S.Regular R) (hC : 0 ≤ C)
    (hs : ∀ k ∈ s, |(k:ℝ)| ≤ S.P * exp S.q) (ha : ∀ k ∈ s, ‖a k‖ ≤ C * |(k:ℝ)| / S.P^2)
    (x : R.Sample → ℝ) :
    R.law.avg (fun w => ‖poly s (R.filterCoeff a w) (x w)‖) ≤
      sumConstant C * exp (-10080*S.q) := by
  let g (w : R.Sample) (m : Block) := ‖poly (S.slice s m.val) (R.filterCoeff a w) (x w)‖
  have hm (m : Block) : R.law.avg (fun w => g w m) ≤
      majorant (depth m.val) C * exp (-10080*S.q) :=
    (S.effective m hR).mean S.period_pos rfl (Nat.cast_nonneg m.val) (depth_add m.val)
      x (S.in_band m s) (fun _ h => S.coefficient hC ha (mem_filter.mp h).1)
  have hu (w : R.Sample) : ‖poly s (R.filterCoeff a w) (x w)‖ ≤
      5*C * exp (-10080*S.q) + ∑ m, g w m := by
    rw [S.split s _ _ hs]
    exact (norm_add_le _ _).trans (add_le_add (S.low hC ha w _) (norm_sum_le _ _))
  refine (R.law.mono hu).trans ?_
  rw [Law.add,Law.constant,Law.sum _ _ g,sumConstant,add_mul,sum_mul]
  exact add_le_add le_rfl (sum_le_sum fun _ _ => hm _)

end Scale

end BeyondBox.Pairs
