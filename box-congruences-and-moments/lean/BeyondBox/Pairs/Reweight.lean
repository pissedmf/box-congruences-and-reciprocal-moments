module

public import BeyondBox.Pairs.Order

/-!
# Dropping the exclusion of repeated primes costs only a one-sided inequality
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open BeyondBox.Pairs.Fourier Divisor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Buckets

variable (D : Buckets ι) (n : ι → ℕ)

def multiplier := ∏ j, (2*mass (D.primes j)) ^ n j / (n j).factorial

omit [DecidableEq ι] in
theorem multiplier_pos : 0 < D.multiplier n :=
  prod_pos fun j _ => by have := D.pos j; positivity

theorem normalize :
    (Fintype.card (Orders n):ℝ) * D.multiplier n =
      (2:ℝ)^Fintype.card (D.model n).Slot * D.factor n := by
  have hp : (∏ j, ((n j).factorial : ℝ)) ≠ 0 :=
    (prod_pos fun _ _ => by positivity).ne'
  have hh : Fintype.card (D.model n).Slot = ∑ j, n j := by
    change Fintype.card (Slot n) = _
    rw [Fintype.card_sigma]
    simp
  rw [number,Nat.cast_prod,multiplier,prod_div_distrib,mul_div_cancel₀ _ hp,hh]
  simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,factor]

variable {F : ℝ → ℂ} (b : ℝ) (hc : HasCompactSupport F) (hd : Continuous F)
include hc hd

theorem point (w : D.Sample n) (hw : Function.Injective (D.picked n w)) :
    score (translate F b) (D.output n w) / D.output n w ≤
      (Fintype.card (Orders n):ℝ) * D.multiplier n *
        ((D.model n).law.w w * (D.model n).Z (translate F b) w) := by
  rw [D.normalize,D.probability]
  refine (div_le_div_of_nonneg_right ((D.indices n w hw).bound b hc hd)
    (Nat.cast_nonneg _)).trans_eq ?_
  have hf := D.positive n
  have hm := D.output_pos n w
  field_simp

theorem compare {s : Finset ℕ} (hs : ∀ m ∈ s, D.represented n m) :
    ∑ m ∈ s, score (translate F b) m / m ≤
      D.multiplier n * (D.model n).law.avg ((D.model n).Z (translate F b)) := by
  obtain ⟨f,hi,hf⟩ := D.collect n hs
  let u (m : ℕ) := score (translate F b) m / m
  let v (w : D.Sample n) := (D.model n).law.w w * (D.model n).Z (translate F b) w
  let r : ℝ := Fintype.card (Orders n)
  have hp : 0 < r := by unfold r; positivity
  have hu : ∑ t : (↥s × Orders n), u t.1.val = r * ∑ m ∈ s, u m := by
    rw [Fintype.sum_prod_type,mul_sum,← sum_attach s (fun m => r * u m)]
    exact sum_congr rfl fun i _ => by simp [r]
  have hv : ∑ t : (↥s × Orders n), v (f t) ≤ ∑ w, v w := by
    rw [← sum_image hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
      mul_nonneg ((D.model n).law.nonneg w) ((D.model n).nonneg b hc hd w)
  have h (t) (_ : t ∈ univ) : u t.1.val ≤ r * D.multiplier n * v (f t) := by
    rw [← (hf t).2]
    exact D.point n b hc hd _ (hf t).1
  have he := sum_le_sum h
  rw [hu,← mul_sum] at he
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg hp.le (D.multiplier_pos n).le))

end Buckets

end BeyondBox.Pairs
