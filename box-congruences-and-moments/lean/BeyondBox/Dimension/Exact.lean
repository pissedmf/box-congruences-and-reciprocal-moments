module

public import BeyondBox.Dimension.Upper

/-!
# Exact Hausdorff dimension of the coefficients satisfying the offset recurrence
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

theorem dim_upper {S : Set ℝ}
    (h : ∀ s : ℝ, c < s → μH[s] S = 0) : dimH S ≤ ENNReal.ofReal c := by
  by_contra! hh
  obtain ⟨s,hs,hc',hs'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hh
  have ht : c < s := lt_of_not_ge (fun he => hc'.not_ge (ENNReal.ofReal_le_ofReal he))
  rw [ENNReal.ofReal_eq_coe_nnreal hs] at hs'
  have hv := hausdorffMeasure_of_lt_dimH hs'
  exact (by decide : (0:ℝ≥0∞) ≠ ⊤) ((h s ht).symm.trans hv)

theorem dim_lower {S : Set ℝ} (hc : 0 < c)
    (h : ∀ s : ℝ, 0 < s → s < c → ENNReal.ofReal s ≤ dimH S) :
    ENNReal.ofReal c ≤ dimH S := by
  by_contra! hh
  obtain ⟨s,_,hs',hc'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hh
  have hs := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hs')
  exact hs'.not_ge (h s hs ((ENNReal.ofReal_lt_ofReal_iff hc).mp hc'))

theorem Family.full_dimension (F : Family) {S : Set ℝ} (h : S ⊆ coefficients F.d)
    (hv : ∀ᵐ x ∂volume, x ∈ unit → F.value x ∈ S) :
    dimH S = ENNReal.ofReal (exponent F.d) := by
  have he := exponent_pos F.degree
  refine le_antisymm (dim_upper (c:=exponent F.d) (fun _ hs =>
    measure_mono_null h (upper_null F.degree hs))) (dim_lower he fun s hp hs =>
      F.mass_dimension hp hs ?_)
  intro hz
  have ha : ∀ᵐ x ∂volume, x ∈ unit → False := by
    have hn : ∀ᵐ x ∂volume, x ∉ F.addresses S := by
      rw [ae_iff]
      simpa using hz
    filter_upwards [hv,hn] with x hx ht
    exact fun hu => ht ⟨hu,hx hu⟩
  obtain ⟨_,_,ht⟩ := exists_address ha
  exact ht

theorem dimension (hd : 2 ≤ d) :
    dimH (coefficients d) = ENNReal.ofReal (((d:ℝ)+1)/(2*d)) := by
  let F : Family := ⟨d,hd⟩
  exact F.full_dimension (fun _ h => h) F.members

theorem three_quarters :
    dimH (coefficients 2) = 3/4 := by
  rw [dimension (le_refl 2)]
  norm_num [ENNReal.ofReal_div_of_pos]

end Cantor

end Correlation

end BeyondBox.Pairs
