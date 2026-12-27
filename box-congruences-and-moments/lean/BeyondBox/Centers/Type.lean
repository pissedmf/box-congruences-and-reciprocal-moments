module

public import BeyondBox.Obstruction.Dimension
public import BeyondBox.Mechanism.Exact

/-!
# A uniform form of the Diophantine hypothesis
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

structure Quality (α θ A : ℝ) : Prop where
  pos : 0 < θ
  small : θ ≤ 1/2
  one : 1 ≤ A
  inequality : ∀ n : ℕ, 0 < n → ∀ z : ℤ,
    1 ≤ A * ((n:ℝ)^(1-θ) * |α*n-z|^θ)

theorem eventual_type (hi : Irrational α) (h : Limit.exponent α < (θ⁻¹:ℝ))
    (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, 1 ≤ (n:ℝ)^(1-θ) * |α*n-z|^θ := by
  have hn : ¬ ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, α ≠ m / n ∧ |α - m / n| < 1 / (n:ℝ)^θ⁻¹ :=
    fun hf => h.not_ge (Limit.le_exponent ⟨1,hf⟩)
  filter_upwards [not_frequently.mp hn,eventually_gt_atTop 0] with n hh hN z
  have hp : 0 < (n:ℝ) := by positivity
  have hz : α ≠ (z:ℝ)/n := by simpa using hi.ne_rational z n
  have hb : 1/(n:ℝ)^θ⁻¹ ≤ |α-z/n| := le_of_not_gt fun hg => hh ⟨z,hz,hg⟩
  rw [sub_div' hp.ne',abs_div,abs_of_pos hp,div_le_div_iff₀ (by positivity) hp,one_mul] at hb
  have he := rpow_le_rpow hp.le hb hθ.le
  rw [mul_rpow (abs_nonneg _) (by positivity),rpow_inv_rpow hp.le hθ.ne'] at he
  rw [rpow_sub hp,rpow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,mul_comm]
  exact he

theorem quality (hi : Irrational α) (h : Limit.exponent α < (θ⁻¹:ℝ))
    (hθ : 0 < θ) (hθ' : θ ≤ 1/2) : ∃ A, Quality α θ A := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventual_type hi h hθ)
  have ha (n : ℕ) (hn : n ∈ segmentN M) : ∀ᶠ A : ℝ in atTop, ∀ z : ℤ,
      1 ≤ A * ((n:ℝ)^(1-θ) * |α*n-z|^θ) := by
    have hn' := (seg.mp hn).1
    obtain ⟨η,he,hz⟩ := Limit.isolated (hi.mul_natCast hn'.ne')
    filter_upwards [eventually_ge_atTop (1/((n:ℝ)^(1-θ) * η^θ)),eventually_ge_atTop 0]
      with A hA hp z
    exact ((div_le_iff₀ (by positivity)).mp hA).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (rpow_le_rpow he.le (hz z) hθ.le) (by positivity)) hp)
  obtain ⟨A,hA,hf⟩ := ((eventually_ge_atTop 1).and ((eventually_all_finset _).mpr ha)).exists
  refine ⟨A,hθ,hθ',hA,fun n hn z => ?_⟩
  rcases le_total n M with hm|hm
  · exact hf n (seg.mpr ⟨hn,hm⟩) z
  exact one_le_mul_of_one_le_of_one_le hA (hM n hm z)

end Centers

end BeyondBox.Pairs
