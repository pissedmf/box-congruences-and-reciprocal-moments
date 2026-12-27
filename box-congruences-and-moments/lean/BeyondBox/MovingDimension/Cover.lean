module

public import BeyondBox.MovingDimension.Decay
public import BeyondBox.MovingDimension.Interpolation

/-!
# Covering one failed count and summing over a geometric mesh
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Real BeyondBox.Pairs.Spectrum BeyondBox.SelbergArc
open scoped Classical

namespace BeyondBox.MovingDimension

open scoped Topology ENNReal

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ}
variable {N M i j m : ℕ} {μ t θ ε D d K c C A γ δ p q u v x y a b r : ℝ}

variable {ρ : ℝ≥0∞} {B : ℝ}

open BeyondBox.Pairs.Variance (law)

/-- The same radius works for the entire width grid at level `j`. -/
def radius (δ K γ t : ℝ) (j : ℕ) := δ/(64*K)*(γ^j)^(-t)

theorem radius_small (hg : 1 < γ) (ht : 0 < t) (hρ : 0 < ρ) (δ K : ℝ) :
    ∀ᶠ j : ℕ in atTop, radius δ K γ t j ≤ exp (-1) ∧
      ENNReal.ofReal (radius δ K γ t j) ≤ ρ := by
  have h : Tendsto (radius δ K γ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using! ((tendsto_rpow_neg_atTop ht).comp
      (tendsto_pow_atTop_atTop_of_one_lt hg)).const_mul (δ/(64*K))
  have he := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at he
  exact (h.eventually (ge_mem_nhds (exp_pos _))).and (he.eventually (ge_mem_nhds hρ))

theorem radius_le (hδ : 0 < δ) (hK : 0 < K) (hg : 1 < γ)
    (hi : i ∈ mesh γ (ranges K γ t j)) :
    radius δ K γ t j ≤ δ*width γ i/8 := by
  have h₀ := zero_lt_one.trans hg
  have he := ((mesh_iff hg).mp hi).2
  unfold ranges at he
  have h := (inv_le_inv₀ (by positivity : 0 < 8*K*(γ^j)^t) (by positivity)).mpr he
  rw [radius,width,rpow_neg (by positivity)]
  calc
    _ = δ*(8*K*(γ^j)^t)⁻¹/8 := by field_simp; norm_num
    _ ≤ _ := by gcongr

theorem fee_power (hp : 0 < r) (hr : r ≤ exp (-1)) (D : ℝ) :
    fee D r ≤ r^D := by
  have hh : log r ≤ -1 := (log_le_iff_le_exp hp).mpr hr
  exact div_le_self (by positivity) (one_le_pow₀ (by linarith : 1 ≤ -log r))

private theorem power_cost (hg : 1 < γ) (ha : 0 < A) (B D t d : ℝ) (j : ℕ) :
    2/(A*(γ^j)^(-t)) * (B*(γ^j)^(-d)) * (A*(γ^j)^(-t))^D =
      (2/A*B*A^D) * (γ^(t*(1-D)-d))^j := by
  have h₀ := zero_lt_one.trans hg
  have h : 0 < γ^j := by positivity
  rw [mul_rpow ha.le (by positivity),← rpow_mul h.le,← rpow_mul_natCast h₀.le,
    mul_comm _ (j:ℝ),rpow_natCast_mul h₀.le,
    show t*(1-D)-d = t + (-d) + (-t)*D by ring,rpow_add h,rpow_add h,
    rpow_neg h.le t]
  field_simp

def testSet (s : ℕ → Finset ι) (ξ : ι → ℝ) (N : ℕ) (u p A : ℝ) :=
  deviation s ξ N u p A ∩ Set.Ico 0 1

theorem test_cover (hD : 0 ≤ D) (hg : 1 < γ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hK : 0 < K) (hc : 0 < c) (hcard : ((s N).card:ℝ) ≤ 2*c*N^2)
    (hr : radius δ K γ t j ≤ exp (-1)) (hρ : ENNReal.ofReal (radius δ K γ t j) ≤ ρ)
    (hi : i ∈ mesh γ (ranges K γ t j))
    (hB : law.real (neighborhood s ξ N u (width γ i) δ c) ≤ B*(γ^j)^(-d)) :
    content D ρ (testSet s ξ N u (width γ i) (δ*c)) ≤ ENNReal.ofReal
      ((2/(δ/(64*K))*B*(δ/(64*K))^D) * (γ^(t*(1-D)-d))^j) := by
  have h₀ := zero_lt_one.trans hg
  have hp := width_pos hg i
  have hr₀ : 0 < radius δ K γ t j := by unfold radius; positivity
  have hr₁ := hr.trans_lt (exp_lt_one_iff.mpr (by norm_num))
  have ha := cover (B:=neighborhood s ξ N u (width γ i) δ c) hD hr₀ hr₁ hρ
    (show testSet s ξ N u (width γ i) (δ*c) ⊆ Set.Ico 0 1 from Set.inter_subset_right)
    (fun _ hx _ hy => neighborhood_mem hδ hδ' hp hc hcard hx.1
      (hy.trans (radius_le hδ hK hg hi)))
  refine ha.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← power_cost hg (by positivity : 0 < δ/(64*K))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2/radius δ K γ t j))
    (fee_power hr₀ hr D) (fee_nonneg D hr₀.le)
    (mul_nonneg (by positivity) (measureReal_nonneg.trans hB))

def block (s : ℕ → Finset ι) (ξ : ι → ℝ) (γ δ c K t : ℝ)
    (neg : Bool) (j m : ℕ) : Set ℝ :=
  ⋃ i ∈ mesh γ (ranges K γ t j),
    testSet s ξ (size γ m) (left neg (width γ i)) (width γ i) (δ*c)

private theorem reciprocal (hg : 1 < γ) (hK : 0 < K) (ht : 0 < t)
    (hm : j ≤ m) (hi : i ∈ mesh γ (ranges K γ t j)) :
    (width γ i)⁻¹ ≤ 8*K*(size γ m:ℝ)^t := by
  rw [width,inv_inv]
  have h := (pow_le_pow_right₀ hg.le hm).trans (grid_size hg m).1
  have h₀ := zero_lt_one.trans hg
  exact (((mesh_iff hg).mp hi).2).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h ht.le) (by positivity))

private theorem scale_fits_real (ht : t < 2) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K*x^t ≤ x^2 := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr ht)).eventually (eventually_ge_atTop K),
    eventually_gt_atTop 0] with x h hx
  change K ≤ x^(2-t) at h
  rw [rpow_sub hx,rpow_two] at h
  exact (le_div_iff₀ (by positivity)).mp h

private theorem geometric_sum (hg : 1 < γ) (he : t*(1-D) < d) (C : ℝ) :
    Summable fun j : ℕ => 3*C*(j*(γ^(t*(1-D)-d))^j) := by
  have h₀ := zero_lt_one.trans hg
  have hh : ‖γ^(t*(1-D)-d)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact rpow_lt_one_of_one_lt_of_neg hg (sub_neg.mpr he)
  simpa only [pow_one] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 hh).mul_left (3*C)

theorem Variance.blocks (hv : Variance s ξ μ) (hμ : 2 ≤ μ) (ht : 0 < t)
    (hd : 0 < d) (hd' : d < gain μ t) (hK : 0 < K) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hc : 0 < c) (hcard : Growth s c) (hg : 1 < γ) (hρ : 0 < ρ)
    (hD : 0 ≤ D) (he : t*(1-D) < d) (neg : Bool) :
    ∃ f : ℕ → ℝ, Summable f ∧ ∀ᶠ j : ℕ in atTop, 0 ≤ f j ∧
      ∀ m : ℕ, j ≤ m → content D ρ (block s ξ γ δ c K t neg j m) ≤ ENNReal.ofReal (f j) := by
  obtain ⟨B,hB,h⟩ := hv.neighborhood_rate hμ ht hd hd' (by positivity : 0 < 8*K) hδ hδ' hc
  let L := 2/(δ/(64*K))*B*(δ/(64*K))^D
  have hL : 0 < L := by unfold L; positivity
  have h₀ := zero_lt_one.trans hg
  have ht' : t < 2 := by linarith [gain_le hμ ht]
  have hl := (tendsto_pow_atTop_atTop_of_one_lt hg).eventually (scale_fits_real ht' (8*K))
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((sized hg).eventually
    (h.and (hcard.eventually_bounds hc zero_lt_one)))
  refine ⟨_,geometric_sum hg he L,?_⟩
  filter_upwards [radius_small hg ht hρ δ K,hl,eventually_gt_atTop 0,eventually_ge_atTop k]
      with j hr hj hj₀ hjk
  refine ⟨by positivity,fun m hm => ?_⟩
  obtain ⟨hb,_,hM⟩ := hk m (hjk.trans hm)
  norm_num only [show (1:ℝ)+1 = 2 by norm_num] at hM
  have hn := (pow_le_pow_right₀ hg.le hm).trans (grid_size hg m).1
  have hn' := (pow_pos h₀ j).trans_le hn
  have hb' (u : ℝ) (i : ℕ) (hi : i ∈ mesh γ (ranges K γ t j)) :
      content D ρ (testSet s ξ (size γ m) u (width γ i) (δ*c)) ≤
        ENNReal.ofReal (L*(γ^(t*(1-D)-d))^j) := by
    refine test_cover hD hg hδ hδ' hK hc hM hr.1 hr.2 hi ?_
    refine (hb u _ (width_pos hg i) (width_le hg hi)
      (reciprocal hg hK ht hm hi)).trans ?_
    rw [rpow_neg (by positivity),rpow_neg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (rpow_le_rpow (by positivity) hn hd.le)) hB.le
  unfold block
  refine (measure_biUnion_finset_le ..).trans ((sum_le_sum fun i hi => hb' _ i hi).trans ?_)
  rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_right (mesh_card hg hj₀
    (show ranges K γ t j ≤ (γ^j)^2 from hj)) (by positivity : 0 ≤ L*(γ^(t*(1-D)-d))^j)).trans ?_
  exact le_of_eq (by ring)

end BeyondBox.MovingDimension
