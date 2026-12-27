module

public import BeyondBox.Centers.Type

/-!
# Diophantine upper limit on simultaneous short directions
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

theorem Quality.double (ha : Quality α θ A) : Quality (2*α) θ (2*A) := by
  have ht := ha.pos
  have hs := ha.small
  have hA := ha.one
  refine ⟨ht,hs,by linarith,fun n hn z => ?_⟩
  have hh := ha.inequality (2*n) (by omega) z
  push_cast at hh
  rw [mul_rpow (by norm_num) (by positivity),← mul_assoc α 2,mul_comm α] at hh
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show 1-θ ≤ 1 by linarith)
  rw [rpow_one] at h
  refine hh.trans ?_
  calc
    _ ≤ A * ((2 * (n:ℝ)^(1-θ)) * |2*α*n-z|^θ) := by gcongr
    _ = _ := by ring

def cap (θ A : ℝ) (m n : ℕ) := 16*A*(m:ℝ)^(1-θ)*(n:ℝ)^(1-2*θ)

theorem Quality.cap_pos (ha : Quality α θ A) (hm : 0 < m) (hn : 0 < n) :
    0 < cap θ A m n := by
  have hA := ha.one
  unfold cap
  positivity

theorem Quality.restrict (ha : Quality α θ A) (hm : 0 < m) (hn : 0 < n)
    (hx : 0 < x) (hd : 0 < d) (hle : (d:ℝ) ≤ m*(n:ℝ)/x) {z : ℤ}
    (hz : |α*d-z| ≤ 8/(n*x)) : 2*x ≤ cap θ A m n := by
  have ht := ha.pos
  have hs := ha.small
  have hA := ha.one
  have hn' : 0 < (n:ℝ) := by positivity
  have h : (8:ℝ)^θ ≤ 8 := by
    convert rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
      (show θ ≤ 1 by linarith) using 1
    rw [rpow_one]
  have hh : 1 ≤ A * ((m*(n:ℝ)/x)^(1-θ) * (8/(n*x))^θ) := by
    refine (ha.inequality d hd z).trans ?_
    gcongr
    linarith
  rw [div_rpow (by positivity) hx.le,mul_rpow (by positivity) hn'.le,
    div_rpow (by norm_num) (by positivity),mul_rpow hn'.le hx.le] at hh
  replace hh := hh.trans (show _ ≤ A * (((m:ℝ)^(1-θ)*(n:ℝ)^(1-θ)/x^(1-θ)) *
    (8/((n:ℝ)^θ*x^θ))) by gcongr)
  have he : (n:ℝ)^(1-θ) = (n:ℝ)^(1-2*θ) * (n:ℝ)^θ := by
    rw [← rpow_add hn']; ring_nf
  rw [he,rpow_sub hx,rpow_one] at hh
  unfold cap
  field_simp at hh
  ring_nf at hh ⊢
  linarith

end Centers

end BeyondBox.Pairs
