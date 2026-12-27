module

public import BeyondBox.TwistMinimum.Basic
public import BeyondBox.TwistPlanar.Euler
public import BoxMoments.Pairing.Orient

/-!
# Harmonic cost weighted by the content divisors of the modulus
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.TwistFrames BeyondBox.TwistDirections
open scoped Classical

namespace BeyondBox.TwistMinimum

def weight (u e : ℕ) := (Nat.gcd (u^2) e:ℝ) / e

theorem sum_weight {u : ℕ} (hu : 0 < u) (N : ℕ) :
    (∑ e ∈ Icc 1 N, weight u e) ≤
    ((u^2).divisors.card:ℝ) * (1 + Real.log N) := by
  let f (e) := (Nat.gcd (u^2) e, e / Nat.gcd (u^2) e)
  let F (p : ℕ × ℕ) := (p.2:ℝ)⁻¹
  have hp (e) : 0 < Nat.gcd (u^2) e := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hi (e) : (f e).1 * (f e).2 = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hinj : Function.Injective f := by
    intro i j he
    exact (hi i).symm.trans ((congrArg (fun p : ℕ × ℕ => p.1 * p.2) he).trans (hi j))
  have he (e) : weight u e = F (f e) := by
    have h : (e:ℝ) = (Nat.gcd (u^2) e:ℝ) * ((f e).2:ℝ) := by
      exact_mod_cast (hi e).symm
    unfold weight F
    conv_lhs => rhs; rw [h]
    rw [← div_div, div_self (by exact_mod_cast (hp e).ne'), one_div]
  have hs : (Icc 1 N).image f ⊆ (u^2).divisors ×ˢ Icc 1 N := by
    intro p h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp he
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,by positivity⟩,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ (Nat.gcd_dvd_right _ _)) (hp e),
        (Nat.div_le_self _ _).trans h₂⟩⟩
  have hh := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  simp only [he]
  rw [← sum_image hinj.injOn]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold F; positivity)).trans ?_
  rw [sum_product]
  simp only [F,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

private theorem divisor_allowance {ε C X : ℝ} (hε : 0 < ε) (hx : 1 < X)
    (hc : C ≤ X^ε) {u : ℕ} (hu : (u:ℝ) ≤ X) :
    C * ((u^2:ℕ):ℝ)^ε ≤ (X^ε)^3 := by
  have hp := zero_lt_one.trans hx
  have h : ((u^2:ℕ):ℝ) ≤ X^2 := by push_cast; gcongr
  refine (mul_le_mul hc (Real.rpow_le_rpow (by positivity) h hε.le)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul hp.le, ← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le]
  congr 1
  push_cast
  ring

theorem weight_eventually {η : ℝ} (hη : 0 < η) (V : ℝ) (_hV : 0 ≤ V) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℕ, 0 < u → (u:ℝ) ≤ X → ∀ U L : ℝ, 0 < U → U ≤ X →
      0 < L → L ≤ (u:ℝ) →
      (216/η + V) * (∑ e ∈ Icc 1 ⌈U * L / η⌉₊, weight u e) + V ≤ X^(lossExp η) := by
  let ε := lossExp η / 6
  have he : 0 < ε := by unfold ε lossExp; positivity
  obtain ⟨C,_,hc⟩ := BoxMoments.Pairing.divisor_subpower he
  have h (c : ℝ) := (tendsto_rpow_atTop he).eventually (eventually_ge_atTop c)
  have hl := (isLittleO_log_rpow_atTop he).bound (show 0 < (1/8:ℝ) by norm_num)
  filter_upwards [eventually_gt_atTop (2:ℝ), eventually_ge_atTop η⁻¹,
    h C, h (216/η+V), h 2, hl] with X hX heta hC hB h2 hlog
  intro u hu hux U L hU hux' hL hLu
  let N := ⌈U * L / η⌉₊
  have hx : 1 < X := by linarith
  have xp : 0 < X := by linarith
  have hn : (N:ℝ) ≤ X^4 := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ U * L / η by positivity)).le.trans ?_
    rw [div_eq_mul_inv]
    have hLx := hLu.trans hux
    calc
      _ ≤ X * X * X + 1 := by gcongr
      _ ≤ X^4 := by nlinarith [one_le_pow₀ hx.le (n := 3),
        mul_le_mul_of_nonneg_right hX.le (by positivity : 0 ≤ X^3)]
  have hn' : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hln : Real.log N ≤ 4 * Real.log X := by
    have h' := Real.log_le_log (by positivity) hn
    rw [Real.log_pow] at h'
    norm_num at h'
    exact h'
  simp only [Real.norm_eq_abs, abs_of_pos (Real.log_pos hx),
    abs_of_pos (Real.rpow_pos_of_pos xp ε)] at hlog
  have hlog' : 1 + Real.log N ≤ X^ε := by linarith
  have hd := (hc (u^2) (by positivity)).trans (divisor_allowance he hx hC hux)
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast hn'
  have hs := (sum_weight hu N).trans (mul_le_mul hd hlog'
    (add_nonneg zero_le_one (Real.log_nonneg hn₁)) (by positivity))
  have hV' : V ≤ X^ε := by linarith [show 0 ≤ (216:ℝ)/η by positivity]
  have hmain := mul_le_mul hB hs (show 0 ≤ ∑ e ∈ Icc 1 N, weight u e by
    apply sum_nonneg; intro e _; unfold weight; positivity) (by positivity)
  refine (add_le_add hmain hV').trans ?_
  have hs₁ : X^ε ≤ (X^ε)^5 := le_self_pow₀ (by linarith) (by decide)
  have hs₂ : 2*(X^ε)^5 ≤ (X^ε)^6 := by
    rw [show (X^ε)^6 = X^ε * (X^ε)^5 by ring]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [show X^(lossExp η) = (X^ε)^6 by
    rw [← Real.rpow_mul_natCast xp.le]
    congr 1
    unfold ε
    push_cast
    ring]
  linarith

end BeyondBox.TwistMinimum
