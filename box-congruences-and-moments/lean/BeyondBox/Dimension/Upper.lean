module

public import BeyondBox.Dimension.Covers

/-!
# The covering exponent of the prime-power offset construction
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
variable {E : Set ℝ} {s c σ ρ : ℝ}

private theorem numerator {q : ℕ} (hq : 4 ≤ q) (hα : α ∈ Set.Ioo (0:ℝ) 1)
    (h : α ∈ interval q a) : 0 ≤ a ∧ a < q := by
  have hp : 4 ≤ (q:ℝ) := by exact_mod_cast hq
  have ht : 0 < (q:ℝ) := by linarith
  obtain ⟨hl,hr⟩ := h
  have hu : (a:ℝ)/q < 1 := by linarith [hα.2,show 0 < 2/(q:ℝ)^2 by positivity]
  have hv : (0:ℝ) < (a:ℝ)/q+3/(q:ℝ)^2 := hα.1.trans_le hr
  have he : 3/(q:ℝ)^2 < 1/q := by field_simp; linarith
  have hh : (-1:ℝ) < a := (div_lt_div_iff_of_pos_right ht).mp
    (by rw [neg_div]; linarith)
  have hi : (-1:ℤ) < a := by exact_mod_cast hh
  rw [div_lt_iff₀ ht,one_mul] at hu
  exact ⟨by omega,by exact_mod_cast hu⟩

theorem upper_null (hd : 2 ≤ d) (hs : exponent d < s) :
    μH[s] (coefficients d) = 0 := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hu := (exponent_pos hd).trans hs
  rw [exponent,div_lt_iff₀ (by positivity : 0 < 2*(d:ℝ))] at hs
  let r := fun n : ℕ => 1/((n:ℝ)^d)^2
  let c := fun n : ℕ => (n:ℝ)^((d:ℝ)-d*(2*s))
  have hc : Summable c := Real.summable_nat_rpow.mpr (by linarith)
  have ht : Tendsto r atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop (show d ≠ 0 by omega)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [r,one_div,Function.comp_def,Pi.inv_def] using ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp h).inv_tendsto_atTop
  apply cover_null (fun n => range (n^d)) (fun n i => interval (n^d) i)
    hu ht hc (fun n => by unfold c; positivity)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by positivity
    refine ⟨by unfold r; positivity,fun i _ => ?_,?_⟩
    · rw [interval,Real.ediam_Icc,Nat.cast_pow]
      exact le_of_eq (congrArg ENNReal.ofReal (by unfold r; ring))
    rw [card_range,Nat.cast_pow]
    unfold r c
    rw [rpow_sub hn',rpow_natCast,rpow_natCast_mul hn'.le,
      rpow_mul (by positivity : 0 ≤ (n:ℝ)^d),rpow_two,one_div,inv_rpow (by positivity),
      div_eq_mul_inv]
  intro x hx
  refine (hx.2.2.and_eventually (eventually_ge_atTop 4)).mono ?_
  rintro n ⟨⟨a,ha⟩,hn⟩
  have he := numerator (hn.trans (Nat.le_self_pow (by omega : d ≠ 0) n)) hx.1 ha
  exact ⟨a.toNat,mem_range.mpr (by omega),by rwa [Int.toNat_of_nonneg he.1]⟩

end Cantor

end Correlation

end BeyondBox.Pairs
