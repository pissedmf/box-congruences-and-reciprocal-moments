module

public import BeyondBox.DyadicMax.Failures
public import Mathlib.Data.Nat.Log

/-!
# From the joint grid bound to all list sizes and all lengths
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Pairs.Variance Filter MeasureTheory

namespace Counter

variable {ι : Type*} (C : Counter ι) {s : Finset ι} {c t β r q K : ℝ}

/-- A uniform block estimate at each size for every fixed power-loss allowance. -/
def BlockEstimates (s : Finset ι) (r q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧
    ∀ᶠ m in atTop, ∀ z ∈ s, C.BlockBound z m r q (A * (scale m)^ε)

/-- The continuum bound at every sufficiently late dyadic list scale. -/
theorem ae_band_rate (hc : 0 < c) (ht : 0 ≤ t) (hβ : 0 ≤ β) (hq : q ≤ 1)
    (h₁ : 2*β-2+t < 0) (h₂ : β*(3-q)-r+t*(2-q) < 0)
    (hB : C.BlockEstimates s r q) :
    ∀ᵐ y ∂law, ∀ᶠ m in atTop, ∀ z ∈ s, ∀ n ≤ 2^(m+1), ∀ p : ℝ,
      c * (scale m)^(-t) ≤ p → p ≤ 1/2 →
      |C.count z n p y - C.mass n * p| ≤
        2 * (scale m)^(-β) * ((scale m)^2 + C.mass n) * p := by
  obtain ⟨ε,hε,hε₁,hε₂⟩ := exists_loss h₁ h₂
  obtain ⟨A,hA,hA'⟩ := hB ε hε
  filter_upwards [C.ae_grid_success hc ht hβ hq hA hε.le hε₁ hε₂ hA'] with y hy
  filter_upwards [hy, eventually_finest hc hβ (by linarith : t+β < 2)] with m hm hmin
  intro z hz n hn p hp hp'
  have hx := scale_pos m
  have hlo : 1 / (scale m)^2 ≤ p :=
    hmin.trans ((div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans hp)
  obtain ⟨d,hd,h₁',h₂'⟩ := bands_cover hp hp' hlo
  refine C.from_table (band_pos d) (band_le_half d) h₂' h₁' fun w hw => ?_
  exact le_of_not_gt fun hh => hm ⟨(z,d),mem_product.mpr ⟨hz,hd⟩,n,hn,w,hw,hh⟩

/-- Relative error at all lengths in a one-sided window. The lower size
`n² ≤ K * mass n` is only used to normalize the last inequality. -/
def Rate (s : Finset ι) (K t β c y : ℝ) : Prop :=
  ∀ᶠ (n : ℕ) in atTop, ∀ z ∈ s, ∀ p : ℝ, c * (n:ℝ)^(-t) ≤ p → p ≤ 1/2 →
    |C.count z n p y / (C.mass n * p) - 1| ≤ 4 * (K+1) * (n:ℝ)^(-β)

private theorem normalize {n : ℕ} {z : ι} {p y X : ℝ}
    (hX : 0 < X) (hlo : X ≤ n) (hhi : (n:ℝ) ≤ 2*X)
    (hp : 0 < p) (hK : 0 < K) (hM : (n:ℝ)^2 ≤ K * C.mass n)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (h : |C.count z n p y - C.mass n * p| ≤ 2 * X^(-β) * (X^2 + C.mass n) * p) :
    |C.count z n p y / (C.mass n * p) - 1| ≤ 4 * (K+1) * (n:ℝ)^(-β) := by
  have hn := hX.trans_le hlo
  have hm : 0 < C.mass n :=
    pos_of_mul_pos_right ((by positivity : 0 < (n:ℝ)^2).trans_le hM) hK.le
  have hmass : X^2 + C.mass n ≤ (K+1) * C.mass n := by
    rw [add_mul, one_mul]
    exact add_le_add_left (((sq_le_sq₀ hX.le hn.le).mpr hlo).trans hM) _
  have hb : X^(-β) ≤ 2 * (n:ℝ)^(-β) := by
    have hh := Real.rpow_le_rpow_of_nonpos hn hhi (neg_nonpos.mpr hβ)
    rw [Real.mul_rpow (by norm_num) hX.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hh
    apply ((inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^β)).mp hh).trans
    have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hβ'
    rw [Real.rpow_one] at ht
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have hmp := mul_pos hm hp
  rw [div_sub_one hmp.ne', abs_div, abs_of_pos hmp, div_le_iff₀ hmp]
  apply h.trans
  calc
    _ ≤ 2 * (2 * (n:ℝ)^(-β)) * ((K+1)*C.mass n) * p := by gcongr
    _ = _ := by ring

/-- Transfer the dyadic estimate to every large integer by taking its lower binary logarithm. -/
theorem ae_rate (hc : 0 < c) (ht : 0 ≤ t) (hβ : 0 ≤ β) (hq : q ≤ 1)
    (h₁ : 2*β-2+t < 0) (h₂ : β*(3-q)-r+t*(2-q) < 0)
    (hB : C.BlockEstimates s r q)
    (hK : 0 < K) (hM : ∀ᶠ (n : ℕ) in atTop, (n:ℝ)^2 ≤ K * C.mass n) :
    ∀ᵐ y ∂law, C.Rate s K t β c y := by
  have hc' : 0 < c * (2:ℝ)^(-t) := by positivity
  filter_upwards [C.ae_band_rate hc' ht hβ hq h₁ h₂ hB] with y hy
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 hy
  unfold Rate
  filter_upwards [hM, eventually_ge_atTop (2^m₀), eventually_ge_atTop 1] with n hn hn₀ hn₁
  intro z hz p hp hp'
  let m := Nat.log 2 n
  have hmm : m₀ ≤ m := Nat.le_log_of_pow_le (by decide) hn₀
  have hmn : 2^m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnm : n ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hlo : scale m ≤ n := by unfold scale; exact_mod_cast hmn
  have hhi : (n:ℝ) ≤ 2 * scale m := by
    unfold scale
    rw [mul_comm, ← pow_succ]
    exact_mod_cast hnm
  have hn' := (scale_pos m).trans_le hlo
  have hpm : c * (2:ℝ)^(-t) * (scale m)^(-t) ≤ p := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (scale_pos m).le]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hn' hhi (neg_nonpos.mpr ht)) hc.le).trans hp
  have hpp : 0 < p := (mul_pos hc (Real.rpow_pos_of_pos hn' _)).trans_le hp
  exact C.normalize (scale_pos m) hlo hhi hpp hK hn hβ (by linarith)
    (hm₀ m hmm z hz n hnm p hpm hp')

end Counter

end BeyondBox.DyadicMax
