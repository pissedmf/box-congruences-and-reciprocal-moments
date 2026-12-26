module

public import BeyondBox.Gauge.Mesh

/-!
# The balance at dimension two t divided by two plus t
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

def dim (t : ℝ) := 2*t/(2+t)

theorem dim_pos (ht : 0 < t) : 0 < dim t := by unfold dim; positivity

theorem dim_lt (ht : 0 < t) (ht' : t < 2) : dim t < 1 := by
  rw [dim,div_lt_one (by positivity)]
  linarith

theorem balance (ht : 0 < t) : t*(2-dim t) = 2*dim t := by
  unfold dim
  field_simp
  ring

def window (K t : ℝ) (N : ℕ) := K * (N:ℝ)^t

def ranges (K γ t : ℝ) (j : ℕ) := 8*K*(γ^j)^t

theorem ranges_fit (hK : 0 < K) (hg : 1 < γ) (hg' : γ ≤ 2)
    (ht : 0 < t) (ht' : t < 2) : Fits γ (window K t) (ranges K γ t) := by
  have h₀ := zero_lt_one.trans hg
  refine Eventually.of_forall fun j N _ hh => ?_
  unfold window ranges
  have he : γ^t ≤ 4 := by
    refine (rpow_le_rpow_of_exponent_le hg.le ht'.le).trans ?_
    rw [rpow_two]
    nlinarith
  rw [pow_succ] at hh
  have hu := rpow_le_rpow (by positivity) hh.le ht.le
  rw [mul_rpow (by positivity) h₀.le] at hu
  calc
    _ ≤ 2*(K*((γ^j)^t*4)) := by gcongr; exact hu.trans (by gcongr)
    _ = _ := by ring

def unitConstant (γ δ K D : ℝ) := C₀ δ / (log γ)^2 * (geometric γ * (8*K)^(2-D))

theorem cancel (hg : 1 < γ) (hK : 0 < K) (ht : 0 < t) (δ : ℝ) (j : ℕ) :
    unitCost γ δ (dim t) j * (geometric γ * (ranges K γ t j)^(2-dim t)) =
    unitConstant γ δ K (dim t) * (1/(j:ℝ)^2) := by
  have hp := zero_lt_one.trans hg
  have ha : ((γ^j)^t)^(2-dim t) = ((γ^j)^2)^(dim t) := by
    rw [← rpow_mul (by positivity),balance ht,rpow_mul (by positivity),rpow_two]
  unfold ranges unitCost unitConstant
  rw [mul_rpow (by positivity) (by positivity),ha]
  have hv := rpow_pos_of_pos (by positivity : 0 < (γ^j)^2) (dim t)
  rw [mul_pow]
  generalize ((γ^j)^2)^(dim t) = z at *
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

end Spectrum

end BeyondBox.Pairs
