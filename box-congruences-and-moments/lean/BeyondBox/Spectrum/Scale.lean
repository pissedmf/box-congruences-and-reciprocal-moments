module

public import BeyondBox.Spectrum.Pairs

/-!
# Two geometric grids for a uniform law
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

def size (γ : ℝ) (j : ℕ) := ⌈γ^j⌉₊

def width (γ : ℝ) (i : ℕ) := (γ^i)⁻¹

def mesh (γ U : ℝ) := (range (⌈U/(γ-1)⌉₊+1)).filter (fun i => 2 ≤ γ^i ∧ γ^i ≤ U)

theorem mesh_iff (hg : 1 < γ) : i ∈ mesh γ X ↔ 2 ≤ γ^i ∧ γ^i ≤ X := by
  rw [mesh,mem_filter,mem_range]
  refine ⟨And.right,fun hh => ⟨?_,hh⟩⟩
  have h : (i:ℝ) ≤ X/(γ-1) := by
    rw [le_div_iff₀ (by linarith)]
    have he := one_add_mul_le_pow (show -2 ≤ γ-1 by linarith) i
    rw [add_sub_cancel] at he
    linarith [hh.2]
  exact Nat.lt_succ_of_le (Nat.cast_le.mp (h.trans (Nat.le_ceil _)))

theorem grid_size (hg : 1 < γ) (j : ℕ) :
    γ^j ≤ (size γ j:ℝ) ∧ (size γ j:ℝ) ≤ 2*γ^j := by
  have hp := zero_lt_one.trans hg
  refine ⟨Nat.le_ceil _,?_⟩
  unfold size
  linarith [one_le_pow₀ hg.le (n:=j),Nat.ceil_lt_add_one (show 0 ≤ γ^j by positivity)]

theorem size_pos (hg : 1 < γ) (j : ℕ) : 0 < size γ j :=
  Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans hg) _)

theorem sized (hg : 1 < γ) : Tendsto (size γ) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hg).eventually
    (eventually_ge_atTop (b:ℝ))] with j hj
  exact Nat.cast_le.mp (hj.trans (grid_size hg j).1)

theorem size_refined (hg : 1 < γ) : ∀ᶠ j in atTop, (size γ j:ℝ) ≤ γ*γ^j := by
  have hp := zero_lt_one.trans hg
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hg).eventually
    (eventually_ge_atTop (1/(γ-1)))] with j hj
  have hh := (div_le_iff₀ (by linarith : 0 < γ-1)).mp hj
  unfold size
  linarith [Nat.ceil_lt_add_one (show 0 ≤ γ^j by positivity)]

theorem width_pos (hg : 1 < γ) (i : ℕ) : 0 < width γ i :=
  inv_pos.mpr (pow_pos (zero_lt_one.trans hg) _)

theorem width_le (hg : 1 < γ) (hi : i ∈ mesh γ X) : width γ i ≤ 1/2 := by
  rw [width,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((mesh_iff hg).mp hi).1

/-- The allowed reciprocal scale may depend on the size. -/
def Controls (x : ℝ) (S : ℕ → ℝ) := ∀ neg : Bool, ∀ ε : ℝ, 0 < ε →
  ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ 1/4 → p⁻¹ ≤ S N →
    |C neg N p x / (N^2*p) - 1/2| < ε

def Fits (γ : ℝ) (S T : ℕ → ℝ) := ∀ᶠ j : ℕ in atTop,
  ∀ N : ℕ, γ^j ≤ N → N < γ^(j+1) → γ*S N ≤ T j

def goodAt (x γ δ : ℝ) (neg : Bool) (m i : ℕ) :=
  x ∉ bad (size γ m) (left neg (width γ i)) (width γ i) (δ*(size γ m:ℝ)^2*width γ i)

def Checks (x γ δ : ℝ) (neg : Bool) (T : ℕ → ℝ) :=
  ∀ᶠ j : ℕ in atTop, ∀ i ∈ mesh γ (T j), goodAt x γ δ neg j i ∧ goodAt x γ δ neg (j+1) i

end Spectrum

end BeyondBox.Pairs
