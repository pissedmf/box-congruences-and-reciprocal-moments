module

public import BeyondBox.Avoid.Local

/-!
# The offset removes the zero determinant when the two denominators are nested
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Grids
namespace Cantor

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

open MeasureTheory

variable {E : Set ℝ} {l : Label} {W : ℝ}


theorem forbidden {A : ℕ} (hb : 2 ≤ (b:ℝ)) (hq : 0 < q)
    (hu : 16*(b:ℝ) ≤ (q:ℝ)^2) (hw : (b:ℝ)^2*W ≤ 1)
    (hc : closeTo b W z) (hz : z ∈ interval q A) : ¬q ∣ b := by
  intro hd
  obtain ⟨a,ha⟩ := hc
  have h₁ : 0 < (b:ℝ) := by linarith
  have h₂ : 0 < (q:ℝ) := by exact_mod_cast hq
  have h₃ : (q:ℝ) ≤ b := by
    exact_mod_cast Nat.le_of_dvd (by exact_mod_cast h₁) hd
  have ht : (b:ℝ)*W ≤ 1/2 := by
    rw [← mul_one (b:ℝ)] at hw
    have h : (b:ℝ)*W ≤ 1/b := (le_div_iff₀ h₁).mpr (by linarith)
    exact h.trans (one_div_le_one_div_of_le (by norm_num) hb)
  have hv : 3/(q:ℝ)^2*b ≤ 3/16 := by field_simp; linarith
  have hl : W < 2/(q:ℝ)^2 := by
    refine lt_of_le_of_lt (b := 1/(b:ℝ)^2) ((le_div_iff₀ (by positivity)).mpr (by linarith)) ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  simp only [interval,Set.mem_Icc,Int.cast_natCast] at hz
  have hu₁ : z-W > (A:ℝ)/q := by linarith [hz.1]
  have hL : (A:ℝ)/q < (a:ℝ)/b := by linarith [abs_le.mp ha]
  have hU : (a:ℝ)/b < (A:ℝ)/q+1/b := by
    have h : 3/(q:ℝ)^2+W < 1/b := (lt_div_iff₀ h₁).mpr (by linarith)
    linarith [hz.2,abs_le.mp ha]
  obtain ⟨m,hm⟩ := hd
  have he : (A:ℝ)/q*b = A*m := by rw [hm,Nat.cast_mul]; field_simp
  rw [lt_div_iff₀ h₁,he] at hL
  rw [div_lt_iff₀ h₁,add_mul,he,div_mul_cancel₀ _ h₁.ne'] at hU
  have hL' : (A:ℤ)*m < a := by exact_mod_cast hL
  have hU' : a < (A:ℤ)*m+1 := by exact_mod_cast hU
  omega

end Cantor

end Correlation

end BeyondBox.Pairs
