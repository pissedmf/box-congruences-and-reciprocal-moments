module

public import BeyondBox.Centers.Losses

/-!
# Rescaling the two cutoff terms to the original list length
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

def factor (θ A : ℝ) (D : ℕ) := 16*A*(D:ℝ)^(1-2*θ)

theorem factor_one (hA : 1 ≤ A) (hθ : θ ≤ 1/2) (hD : 0 < D) :
    1 ≤ factor θ A D :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hA)
    (one_le_rpow (by exact_mod_cast hD) (by linarith))

theorem cap_rescale (θ A : ℝ) (D m : ℕ) (hN : 0 < N) :
    (N:ℝ)*cap θ A m (D*N) =
      factor θ A D * ((N:ℝ)^(2-2*θ)*(m:ℝ)^(1-θ)) := by
  have hx : (N:ℝ)^(2-2*θ) = N*(N:ℝ)^(1-2*θ) := by
    rw [show 2-2*θ = 1+(1-2*θ) by ring,rpow_add (by positivity),rpow_one]
  rw [cap,factor,Nat.cast_mul,mul_rpow (by positivity) (by positivity),hx]
  ring

theorem cap_rescale_sq (θ A : ℝ) (D m : ℕ) (hN : 0 < N) :
    (N:ℝ)^2 * cap θ A m (D*N)^2 =
      factor θ A D^2 * ((N:ℝ)^(4-4*θ)*(m:ℝ)^(2-2*θ)) := by
  rw [← mul_pow,cap_rescale θ A D m hN,mul_pow,mul_pow,
    ← rpow_mul_natCast (by positivity),← rpow_mul_natCast (by positivity)]
  push_cast
  rw [show (2-2*θ)*2 = 4-4*θ by ring,show (1-θ)*2 = 2-2*θ by ring]

theorem linear_scale (hf : 1 ≤ factor θ A D) (hN : 0 < N) (m : ℕ) :
    ((D*N:ℕ):ℝ)*(m+cap θ A m (D*N)) ≤
      (D:ℝ)*factor θ A D*((N:ℝ)*m + (N:ℝ)^(2-2*θ)*(m:ℝ)^(1-θ)) := by
  rw [Nat.cast_mul,mul_assoc,mul_add,cap_rescale θ A D m hN,mul_assoc (D:ℝ),
    mul_add (factor θ A D)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _)
  exact le_mul_of_one_le_left (by positivity) hf

theorem squared_scale (hf : 1 ≤ factor θ A D) (hN : 0 < N) (m : ℕ) :
    ((D*N:ℕ):ℝ)^2*(m+cap θ A m (D*N)^2) ≤
      (D:ℝ)^2*factor θ A D^2*((N:ℝ)^2*m + (N:ℝ)^(4-4*θ)*(m:ℝ)^(2-2*θ)) := by
  rw [Nat.cast_mul,mul_pow,mul_assoc,mul_add,cap_rescale_sq θ A D m hN,
    mul_assoc ((D:ℝ)^2),mul_add (factor θ A D^2)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (sq_nonneg _)
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hf)

end Centers

end BeyondBox.Pairs
