module

public import BeyondBox.DivisorPoisson.UniformBlock
public import BeyondBox.DivisorPoisson.Twists

/-!
# Averaging a digit column at one uniform position
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open Real MeasureTheory Filter DivisorProfile

namespace Rates

variable {r k J : ℕ} {b C : ℝ} (p : Rates r b C)

def weight (T : ℝ) (j : ℕ) (s : ℝ) := T * exp (-p.B * j) * exp (-s)

theorem location_decay {T : ℝ} (hT : 0 < T) :
    ∀ᶠ J : ℕ in atTop, ∀ j ∈ p.active J, ∀ u : ℝ, p.cutoff j < |u| →
      ‖∫ s, phase (-u * p.weight T j s) ∂p.locations‖ ≤ p.tolerance := by
  let a := (p.A-p.B) / (p.m+24 : ℝ)
  have ha : 0 < a := div_pos (sub_pos.mpr (lt_trans
    (by nlinarith [p.hB,p.hb] : p.B < b*p.B) p.size)) (by positivity)
  let D := (p.B+2) * exp p.B / p.B
  filter_upwards [eventually_exp_linear ha 0 (D / (p.tolerance*T))] with J hJ
  intro j hj u hu
  let v := u * (T * exp (-p.B*j.val))
  have hx : a*J ≤ (p.A-p.B)*j.val := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hj' : (J:ℝ) ≤ (p.m+24:ℝ)*j.val := by exact_mod_cast (p.mem_active j).mp hj
    have hpos : 0 < p.A - p.B := sub_pos.mpr (lt_trans
      (by nlinarith [p.hB,p.hb] : p.B < b*p.B) p.size)
    nlinarith [mul_le_mul_of_nonneg_left hj' hpos.le]
  have ht : T * exp (a*J) ≤ |v| := by
    have htp : 0 < T * exp (-p.B*j.val) := mul_pos hT (exp_pos _)
    unfold v
    rw [abs_mul,abs_of_pos htp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu.le htp.le)
    rw [cutoff, mul_left_comm (exp _), ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hT.le
  have hv : 0 < |v| := lt_of_lt_of_le (mul_pos hT (exp_pos _)) ht
  have he (s : ℝ) : -u * p.weight T j s = -v * exp (-s) := by unfold v weight; ring
  simp_rw [he]
  refine (p.location_phase (abs_pos.mp hv)).trans ?_
  rw [div_le_iff₀ hv]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht p.tolerance_pos.le)
  rw [zero_mul, zero_add, div_le_iff₀ (mul_pos p.tolerance_pos hT)] at hJ
  change D ≤ _
  linarith

theorem location_slot {T : ℝ} {j : Fin (p.depth k)}
    (hf : ∀ u : ℝ, p.cutoff j < |u| →
      ‖∫ s, phase (-u * p.weight T j s) ∂p.locations‖ ≤ p.tolerance)
    (ξ : Fin p.m → ℝ) (hξ : ∀ i, ξ i ∈ bandSet k) :
    ‖∫ s, ∏ i, letter r (p.weight T j s) (ξ i) ∂p.locations‖ ≤
      p.decay (p.codim (p.profile ξ j)) := by
  let V := Fin p.m → Fin (r+1)
  let E (v : V) (s : ℝ) := phase (-(column r v ⬝ᵥ ξ) * p.weight T j s)
  let Z := (↑(r+1:ℕ):ℝ)⁻¹ ^ p.m
  have hZ : 0 < Z := by unfold Z; positivity
  have hi (v : V) (_ : v ∈ univ) : Integrable (E v) p.locations := by
    have h : Continuous (E v) := by unfold E weight; fun_prop
    exact Integrable.of_bound h.aestronglyMeasurable 1
      (Eventually.of_forall fun _ => (norm_phase _).le)
  have hm (v : V) (_ : v ∈ univ) :
      ‖∫ s, E v s ∂p.locations‖ ≤
        (if v ∈ near r ξ (p.cutoff j) then 1 else 0) + p.tolerance := by
    split
    · have hh := norm_integral_le_of_norm_le_const (μ := p.locations) (f := E v)
        (C := 1) (Eventually.of_forall fun _ => (norm_phase _).le)
      exact (show ‖∫ s, E v s ∂p.locations‖ ≤ 1 by simpa using hh).trans
        (le_add_of_nonneg_right p.tolerance_pos.le)
    · rename_i hn
      rw [zero_add]
      exact hf _ (lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have hz : Z * (Fintype.card V : ℝ) = 1 := by
    simp only [Z, V, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_pow,
      inv_mul_cancel₀ (by positivity : (↑(r+1:ℕ):ℝ) ≠ 0), one_pow]
  simp_rw [prod_letter]
  rw [integral_const_mul, integral_finsetSum _ hi, norm_mul, norm_pow, norm_inv,
    Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum hm)) hZ.le).trans ?_
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, mul_one, mul_add]
  change Z * _ + Z * ((Fintype.card V:ℝ) * _) ≤ _
  rw [← mul_assoc Z (Fintype.card V:ℝ), hz, one_mul, mul_comm Z]
  refine p.near_bound ξ (p.cutoff j) (p.profile ξ j) ?_ ?_
  · intro v hv
    exact Submodule.subset_span
      ⟨mem_image.mpr ⟨v,mem_univ _,rfl⟩,(mem_filter.mp hv).2⟩
  · exact fun i => (p.threshold_small j).trans (hξ i).1

end Rates

end BeyondBox.DivisorPoisson
