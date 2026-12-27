module

public import BeyondBox.DivisorPoisson.Near
public import BeyondBox.DivisorPoisson.Rates

/-!
# Combining the rank and concentration bounds uniformly in codimension
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open Real Module DivisorProfile
open scoped NNReal

namespace Rates

variable {r : ℕ} {b C : ℝ} (p : Rates r b C)

def decay (c : ℕ) := exp (-(p.h * ((c:ℝ) + 24)))

def tolerance := exp (-(p.h * ((p.m:ℝ) + 24)) - 1)

theorem decay_le (c : ℕ) : p.decay c ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg p.hpos.le (by positivity)))

theorem near_bound (ξ : Fin p.m → ℝ) (y : ℝ)
    (H : Submodule ℝ (Fin p.m → ℝ)) (hH : ∀ v ∈ near r ξ y, column r v ∈ H)
    (hξ : ∀ i, 2*y < |ξ i|) :
    portion r ξ y + p.tolerance ≤ p.decay (p.m - finrank ℝ H) := by
  let c : ℝ := ↑(p.m - finrank ℝ H : ℕ)
  let M := log (↑(r+1:ℕ))
  let t := -(p.h * (c+24))
  have hc : c ≤ p.m := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hu : p.tolerance ≤ exp (t-1) :=
    exp_le_exp.mpr (by unfold t; nlinarith [p.hpos])
  have ha : portion r ξ y ≤ exp (t-1) := by
    rcases le_total ((24*p.h+1)/(M-p.h)) c with hl|hl
    · refine (near_rank r ξ y H hH).trans (exp_le_exp.mpr ?_)
      have hh : 0 < M - p.h := sub_pos.mpr p.hhigh
      change -M * c ≤ t-1
      unfold t
      nlinarith [(div_le_iff₀ hh).mp hl]
    · refine ((near_anti p.hr p.hm ξ y hξ).trans p.small).trans ?_
      apply exp_le_exp.mpr
      unfold t
      change -(p.h * ((24*p.h+1)/(M-p.h) + 24)) - 1 ≤ _
      nlinarith [p.hpos]
  refine (add_le_add ha hu).trans ?_
  change exp (t-1) + exp (t-1) ≤ exp t
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1])
    (exp_pos (t-1)).le).trans ?_
  rw [← exp_add, show 1 + (t-1) = t by ring]

theorem letter_average {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (Y : ι → ℝ)
    (ξ : Fin p.m → ℝ) (y : ℝ)
    (H : Submodule ℝ (Fin p.m → ℝ)) (hH : ∀ v ∈ near r ξ y, column r v ∈ H)
    (hξ : ∀ i, 2*y < |ξ i|)
    (hfar : ∀ v : Fin p.m → Fin (r+1), y < |column r v ⬝ᵥ ξ| →
      ‖∑ i, (w i:ℂ) * phase (-(column r v ⬝ᵥ ξ) * Y i)‖ ≤
        (∑ i, (w i:ℝ)) * p.tolerance) :
    ‖∑ i, (w i:ℂ) * (∏ j, letter r (Y i) (ξ j))‖ ≤
      (∑ i, (w i:ℝ)) * p.decay (p.m - finrank ℝ H) := by
  let W := ∑ i, (w i:ℝ)
  let Z := (↑(r+1:ℕ):ℝ)⁻¹ ^ p.m
  let E (v : Fin p.m → Fin (r+1)) := ∑ i, (w i:ℂ) * phase (-(column r v ⬝ᵥ ξ) * Y i)
  have hW : 0 ≤ W := by unfold W; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  have he : (∑ i, (w i:ℂ) * (∏ j, letter r (Y i) (ξ j))) = (Z:ℂ) * ∑ v, E v := by
    simp only [prod_letter, E, Z, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [sum_comm (f := fun v i => (w i:ℂ) * phase (-(column r v ⬝ᵥ ξ) * Y i)), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, mul_sum (s := univ) (a := (w i:ℂ))]
  have hv (v : Fin p.m → Fin (r+1)) :
      ‖E v‖ ≤ (if v ∈ near r ξ y then W else 0) + W * p.tolerance := by
    split
    · refine (norm_sum_le ..).trans (le_add_of_le_of_nonneg ?_
        (mul_nonneg hW (exp_pos _).le))
      simp only [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (NNReal.coe_nonneg _), W, le_refl]
    · rename_i hn
      rw [zero_add]
      exact hfar v (lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have hz : Z * (Fintype.card (Fin p.m → Fin (r+1)) : ℝ) = 1 := by
    simp only [Z, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_pow,
      inv_mul_cancel₀ (by positivity : (↑(r+1:ℕ):ℝ) ≠ 0), one_pow]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum (fun v _ => hv v)))
    hZ.le).trans ?_
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, mul_add, ← mul_assoc Z
      (↑(Fintype.card (Fin p.m → Fin (r+1))):ℝ), hz, one_mul]
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (p.near_bound ξ y H hH hξ) hW)
  change Z * _ + _ = W * ((↑(near r ξ y).card:ℝ) * Z + p.tolerance)
  ring

end Rates

end BeyondBox.DivisorPoisson
