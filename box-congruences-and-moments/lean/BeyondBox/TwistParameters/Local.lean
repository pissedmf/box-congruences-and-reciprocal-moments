module

public import BeyondBox.TwistParameters.Data

/-!
# Absolute convergence and uniform control of both local brackets
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Strata

def envelope (D : Strata) (t : ℕ) :=
  D.cap * D.mass t * (t : ℝ) ^ (3/4 : ℝ)

/-- A spare sixteenth of a power pays for all neglected local strata. -/
def cost (D : Strata) (t : ℕ) :=
  ((t.divisors.card : ℝ)^2 + 1) * D.envelope t * (t : ℝ) ^ (1/16 : ℝ)

lemma envelope_nonneg (D : Strata) (t : ℕ) : 0 ≤ D.envelope t :=
  mul_nonneg (mul_nonneg D.cap_pos.le (D.nonneg t)) (by positivity)

lemma envelope_le (D : Strata) (t : ℕ) : D.envelope t ≤ D.cost t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [envelope, cost, D.zero]
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
  have hp := D.envelope_nonneg t
  unfold cost
  refine le_trans (b := ((t.divisors.card : ℝ)^2 + 1) * D.envelope t) ?_ ?_
  · exact le_mul_of_one_le_left hp (by linarith [sq_nonneg (t.divisors.card : ℝ)])
  · exact le_mul_of_one_le_right (by positivity) (one_le_rpow ht' (by norm_num))

lemma cost_summable (D : Strata) : Summable D.cost := by
  obtain ⟨B, hB, h⟩ := BoxMoments.Pairing.divisor_subpower
    (show 0 < (1/32 : ℝ) by norm_num)
  have hs := (Real.summable_nat_rpow.mpr
    (show (-17/16 : ℝ) < -1 by norm_num)).mul_left ((B^2 + 1) * D.cap^2)
  refine .of_norm_bounded hs fun t => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg ((D.envelope_nonneg t).trans (D.envelope_le t))]
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [cost, envelope, D.zero, mul_zero, zero_mul]
    positivity
  have ht0 := Nat.pos_of_ne_zero ht
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht0
  have hp : 0 < (t : ℝ) := by linarith
  have hcap := D.cap_pos
  have hm := D.nonneg t
  have hd : (t.divisors.card : ℝ)^2 + 1 ≤ (B^2 + 1) * (t : ℝ)^(1/16 : ℝ) := by
    have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) (h t ht0) 2
    rw [mul_pow, ← Real.rpow_mul_natCast hp.le, show (1/32 : ℝ) * (2 : ℕ) = 1/16 by norm_num] at hu
    linarith [Real.one_le_rpow ht' (show (0 : ℝ) ≤ 1/16 by norm_num)]
  calc
    _ ≤ ((B^2 + 1) * (t : ℝ) ^ (1/16 : ℝ)) *
        (D.cap * (D.cap * (t : ℝ) ^ (-31/16 : ℝ)) * (t : ℝ) ^ (3/4 : ℝ)) *
        (t : ℝ) ^ (1/16 : ℝ) := by
      unfold cost envelope
      exact mul_le_mul_of_nonneg_right (mul_le_mul hd (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (D.density _ ht0) hcap.le) (by positivity))
          (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [show (-17/16 : ℝ) = 1/16 + (-31/16) + 3/4 + 1/16 by norm_num,
        Real.rpow_add hp, Real.rpow_add hp, Real.rpow_add hp]
      ring

lemma summable_of_bound (D : Strata) {f : ℕ → ℝ}
    (h : ∀ t, |f t| ≤ D.envelope t) : Summable f :=
  Summable.of_norm_bounded D.cost_summable fun t => by
    rw [Real.norm_eq_abs]
    exact (h t).trans (D.envelope_le t)

lemma summable (D : Strata) : Summable D.integral := D.summable_of_bound D.upper

lemma constant_pos (D : Strata) : 0 < D.constant := by
  obtain ⟨t, ht⟩ := D.support
  exact D.summable.tsum_pos (fun n =>
    (mul_nonneg D.sector_pos.le (D.nonneg n)).trans (D.lower n)) t
    ((mul_pos D.sector_pos ht).trans_le (D.lower t))

end Strata

namespace Approx

variable {D : Strata} {g : ℕ → ℕ → ℝ} {L θ : ℝ}

/-- The order of summation may be reversed at finite sieve level. -/
lemma exchange (h : Approx D g L θ) :
    ∑ e ∈ cuts L, mob e.2 * weight g e =
      ∑' t, kernel L t (fun s => g s t) := by
  have hs (e : ℕ × ℕ) (_ : e ∈ cuts L) :
      Summable fun t => mob e.2 * (if e.1 * e.2 ∣ t then g e.1 t else 0) := by
    apply Summable.mul_left
    apply D.summable_of_bound
    intro t
    split
    · next hd => exact h.bound _ _ (dvd_trans (dvd_mul_right _ _) hd)
    · rw [abs_zero]
      exact D.envelope_nonneg _
  simp_rw [weight, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  apply tsum_congr
  intro t
  simp only [kernel, mul_ite, mul_zero]

lemma pointwise (h : Approx D g L θ) (hL : 1 ≤ L) (hθ : 0 < θ ∧ θ ≤ 1/16)
    (t : ℕ) :
    |kernel L t (fun s => g s t) - D.integral t| ≤ D.cost t * L ^ (-θ) := by
  have h0 := zero_le_one.trans hL
  rcases eq_or_ne t 0 with rfl | ht
  · have hz (s : ℕ) : g s 0 = 0 := by
      have hu := h.bound s 0 (dvd_zero s)
      simpa [D.zero] using hu
    have hi : D.integral 0 = 0 := by simpa [D.zero] using D.upper 0
    simp [kernel, hz, hi, Strata.cost, Strata.envelope, D.zero]
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
  by_cases htL : (t : ℝ) ≤ L
  · rw [kernel_exact (Nat.pos_of_ne_zero ht) htL]
    exact (h.diagonal t htL).trans (mul_le_mul_of_nonneg_right
      (D.envelope_le t) (by positivity))
  have hu : 1 ≤ (t : ℝ)^(1/16 : ℝ) * L ^ (-θ) := by
    rw [Real.rpow_neg h0, ← div_eq_mul_inv, one_le_div (by positivity : 0 < L ^ θ)]
    exact (Real.rpow_le_rpow h0 (le_of_not_ge htL) hθ.1.le).trans
      (Real.rpow_le_rpow_of_exponent_le ht' hθ.2)
  have hk := kernel_bound (L := L) (Nat.pos_of_ne_zero ht) (D.envelope_nonneg t)
    (f := fun s => g s t) (fun s hs => h.bound s _ (Nat.mem_divisors.mp hs).1)
  refine (abs_sub _ _).trans ((add_le_add hk (D.upper _)).trans ?_)
  change (t.divisors.card : ℝ)^2 * D.envelope t + D.envelope t ≤ _
  rw [← add_one_mul, Strata.cost, mul_assoc _ ((t : ℝ) ^ (1/16 : ℝ))]
  have he := D.envelope_nonneg t
  exact le_mul_of_one_le_right (by positivity) hu

/-- Replacing both local cutoffs by the exact strata loses a power of the
resolution, uniformly for the upper and lower tests. -/
theorem error (h : Approx D g L θ) (hL : 1 ≤ L) (hθ : 0 < θ ∧ θ ≤ 1/16) :
    |(∑ e ∈ cuts L, mob e.2 * weight g e) - D.constant| ≤
      (∑' t, D.cost t) * L ^ (-θ) := by
  let a := fun t => kernel L t (fun s => g s t)
  have hm := D.cost_summable.mul_right (L ^ (-θ))
  have hb (t : ℕ) : ‖a t - D.integral t‖ ≤ D.cost t * L ^ (-θ) := by
    rw [Real.norm_eq_abs]
    exact h.pointwise hL hθ t
  have hd : Summable fun t => a t - D.integral t := Summable.of_norm_bounded hm hb
  have ha : Summable a := (hd.add D.summable).congr fun t => sub_add_cancel _ _
  rw [h.exchange, Strata.constant, ← ha.tsum_sub D.summable, ← Real.norm_eq_abs,
    ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hd.norm).trans (hd.norm.tsum_le_tsum hb hm)

end Approx

end BeyondBox.TwistParameters
