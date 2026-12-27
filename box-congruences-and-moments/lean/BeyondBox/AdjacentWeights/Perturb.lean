module

public import BeyondBox.AdjacentWeights.Lower
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Positive perturbations at the critical scale
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.AdjacentWeights

section
variable {q H K : ℕ} [Fact q.Prime] {c : ZMod q} {P D δ : ℝ}

def tilt (b : ℕ → ℝ) (t : ℝ) (u : ℕ) := 1 + t * b u

theorem amp_tilt (c : ZMod q) (H K : ℕ) (b : ℕ → ℝ) (t : ℝ) (k : ZMod q) :
    amp c H K (tilt b t) k = amp c H K 1 k + (t : ℂ) * amp c H K b k := by
  rw [amp,amp,amp,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [tilt,Pi.one_apply]
  push_cast
  ring

theorem variance_nonneg (c : ZMod q) (H K : ℕ) (b : ℕ → ℝ) :
    0 ≤ variance c H K b := by
  unfold variance
  positivity

theorem parallelogram (c : ZMod q) (H K : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    variance c H K (tilt b t) + variance c H K (tilt b (-t)) =
      2 * (variance c H K 1 + t^2 * variance c H K b) := by
  simp only [parseval,← mul_div_assoc,← add_div]
  congr 1
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [spec,spec,spec,spec,amp_tilt,amp_tilt,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg]
  have h := parallelogram_law_with_norm ℂ (amp c H K 1 k) ((t : ℂ) * amp c H K b k)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at h
  linear_combination ‖BeyondBox.Pairs.Targets.progression k H‖^2 * h

theorem choose_tilt (c : ZMod q) (H K : ℕ) (b : ℕ → ℝ) (δ : ℝ) :
    ∃ t, (t = δ ∨ t = -δ) ∧ δ^2 * variance c H K b ≤ variance c H K (tilt b t) := by
  have h := parallelogram c H K b δ
  have h₀ := variance_nonneg c H K 1
  rcases le_total (variance c H K (tilt b δ)) (variance c H K (tilt b (-δ))) with hh|hh
  · exact ⟨-δ,Or.inr rfl,by linarith⟩
  exact ⟨δ,Or.inl rfl,by linarith⟩

def Perturbation (H : ℕ) (δ : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ u, |w u - 1| ≤ δ ∧ 0 < w u) ∧
  ∀ u v : ℕ, 1 ≤ u → v ≤ H → |∑ i ∈ Icc u v, (w i - 1)| ≤ 2*δ

theorem positive_weights (s : Scale q H K P) (hd : DivBound q D) (hD : D ≤ P)
    (hc : c ≠ 0) (hδ : 0 < δ) (hu : δ ≤ 1/2) :
    ∃ w, Perturbation H δ w ∧ δ^2 * (P^9 / 4096000000) ≤ variance c H K w ∧
      ∃ b t, Adjacent H b ∧ (t = δ ∨ t = -δ) ∧ w = tilt b t := by
  obtain ⟨b,hb,hl⟩ := obstruction s hd hD hc
  obtain ⟨t,ht,hv⟩ := choose_tilt c H K (paired H b) δ
  have he : |t| = δ := by rcases ht with h|h <;> simp [h,abs_of_pos hδ]
  refine ⟨tilt (paired H b) t,⟨?_,?_⟩,(mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans hv,
    paired H b,t,isAdjacent _ hb,ht,rfl⟩
  · intro u
    rw [tilt,add_sub_cancel_left]
    have h : |t * paired H b u| ≤ δ := by
      rw [abs_mul,he]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (paired_abs H u hb) hδ.le
    exact ⟨h,by linarith [(abs_le.mp h).1]⟩
  intro u v h₁ h₂
  simp only [tilt,add_sub_cancel_left,← mul_sum,abs_mul,he]
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (interval hb h₁ h₂) hδ.le

theorem relative_count {w f : ℕ → ℝ} (h : Perturbation H δ w)
    (hf : ∀ i ∈ Icc 1 H, 0 ≤ f i) :
    |(∑ i ∈ Icc 1 H, w i * f i) - ∑ i ∈ Icc 1 H, f i| ≤ δ * ∑ i ∈ Icc 1 H, f i := by
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [show w i * f i - f i = (w i - 1) * f i by ring,abs_mul,abs_of_nonneg (hf i hi)]
  exact mul_le_mul_of_nonneg_right (h.1 i).1 (hf i hi)

end

section
open Real Filter

theorem eventual_obstruction :
    ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime], ∀ a : ZMod q, a ≠ 0 →
      let H := side q
      let K := targets q
      let P := root q
      (∃ b : ℕ → ℝ, Adjacent H b ∧ (∀ u, |b u| ≤ 1) ∧
        P^9 / 4096000000 ≤ variance (-a⁻¹) H K b ∧
        (H : ℝ)^4 / ((q : ℝ)^2 * K) / 8192000000 ≤ variance (-a⁻¹) H K b) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∃ w, Perturbation H δ w ∧
        δ^2 * (P^9 / 4096000000) ≤ variance (-a⁻¹) H K w ∧
        ∃ b t, Adjacent H b ∧ (t = δ ∨ t = -δ) ∧ w = tilt b t) ∧
      (∃ w, Perturbation H (1/P) w ∧ P^7/4096000000 ≤ variance (-a⁻¹) H K w) := by
  filter_upwards [eventual_scale,eventual_divBound (show (0 : ℝ) < 1/31 by norm_num)]
    with q s hd
  intro inst a ha
  have hc := neg_ne_zero.mpr (inv_ne_zero ha)
  have hD : (q : ℝ)^(1/31 : ℝ) ≤ root q := le_rfl
  have hp := s.pos
  have hk := s.kp
  have hq := s.qp
  obtain ⟨b,hb,hv⟩ := obstruction s hd hD hc
  refine ⟨⟨paired (side q) b,isAdjacent _ hb,fun u => paired_abs _ u hb,hv,
    le_trans ?_ hv⟩,fun _ hδ hu => positive_weights s hd hD hc hδ hu,?_⟩
  · rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity),s.eq]
    calc
      _ ≤ (root q ^ 20)^4 := pow_le_pow_left₀ (by positivity) s.hh 4
      _ = root q ^ 71 * root q ^ 9 := by ring
      _ ≤ root q ^ 71 * (2 * (targets q : ℝ)) :=
        mul_le_mul_of_nonneg_left s.kl (by positivity)
      _ = _ := by ring
  have he : 1 / root q ≤ 1 / (2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [s.large])
  obtain ⟨w,hw,hv,-⟩ := positive_weights s hd hD hc (by positivity) he
  exact ⟨w,hw,le_trans (le_of_eq (by field_simp)) hv⟩

end

end BeyondBox.AdjacentWeights
