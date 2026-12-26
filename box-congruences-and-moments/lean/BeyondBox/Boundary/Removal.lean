module

public import BeyondBox.Boundary.Cost

/-!
# All boundary widths on a common set of full address measure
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

def Light (x : ℝ) := ∀ u : ℝ, 0 < u →
  Tendsto (fun N : ℕ => (near N u x)^2 / N) atTop (𝓝 0)

theorem light_of_dyadic
    (h : ∀ k l : ℕ, ∀ᶠ j : ℕ in atTop, x ∉ boundaryEvent (2^j) (k+1) (tolerance l))
    (hx : x ∈ Set.Ico (0:ℝ) 1) : Light x := by
  intro u hu
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (2*u)
  obtain ⟨l,hl⟩ := (tolerance_small.eventually (gt_mem_nhds (half_pos he))).exists
  change tolerance l < ε/2 at hl
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (h k l)
  filter_upwards [eventually_ge_atTop (2^J),eventually_ge_atTop 1] with N hN hn
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hn (by norm_num : (1:ℕ) < 2)
  have hm : J ≤ j+1 := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℕ) < 2)).mp
    exact hN.trans hj'.le
  let M := 2^(j+1)
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hM : M ≤ 2*N := by unfold M; rw [pow_succ']; omega
  have hb : (M:ℝ) ≤ 2*N := by exact_mod_cast hM
  have hm' : 0 < (M:ℝ) := by unfold M; positivity
  have hl' : u/N ≤ (k+1:ℝ)/M := by
    rw [div_le_div_iff₀ hp hm']
    nlinarith [mul_le_mul_of_nonneg_left hb hu.le]
  have hv := near_mono hj'.le hl' x
  have ht : (near M (k+1) x)^2 < tolerance l * M :=
    lt_of_not_ge fun h' => hJ _ hm ⟨hx,h'⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hp]
  exact (pow_le_pow_left₀ (near_nn ..) hv 2).trans_lt
    (ht.trans_le (by nlinarith [mul_pos he hp]))

theorem light_ae : ∀ᵐ x ∂critical (2/3), x ∈ Set.Ico (0:ℝ) 1 → Light x := by
  rw [ae_iff]
  refine critical_null fun ρ hρ => ae_iff.mp ?_
  have h := ae_all_iff.mpr fun k : ℕ => ae_all_iff.mpr fun l : ℕ =>
    boundary_dyadic (by positivity : 0 < (k:ℝ)+1) (tolerance_pos l) hρ
  filter_upwards [h] with x hx
  exact light_of_dyadic hx

theorem light_dim :
    dimH {x ∈ Set.Ico (0:ℝ) 1 | ¬Light x} ≤ ENNReal.ofReal (2/3) := by
  refine Correlation.Cantor.dim_upper fun s hs => ?_
  have ha := (ae_mono (comparison (by norm_num : (0:ℝ) < 2/3) hs)) light_ae
  refine measure_mono_null ?_ (ae_iff.mp ha)
  exact fun _ he hx => he.2 (hx he.1)

open Correlation Cantor

theorem light_addresses (F : Cantor.Family) (hf : F.d = 2) :
    ∀ᵐ x ∂volume, x ∈ unit → Light (F.value x) := by
  have he : 2/3 < Cantor.exponent F.d := by norm_num [Cantor.exponent,hf]
  have ha := addresses_null F (light_dim.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (exponent_pos F.degree)).mpr he))
  have hh : ∀ᵐ x ∂volume, x ∉ F.addresses {y ∈ Set.Ico (0:ℝ) 1 | ¬Light y} := by
    rw [ae_iff]
    simpa using ha
  filter_upwards [hh,F.members] with x hx hv hu
  exact Classical.byContradiction fun hn => hx ⟨hu,⟨(hv hu).1.1.le,(hv hu).1.2⟩,hn⟩

end Spectrum

end BeyondBox.Pairs
