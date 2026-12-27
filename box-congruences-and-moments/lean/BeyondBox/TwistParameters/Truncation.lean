module

public import BeyondBox.TwistParameters.Data

/-!
# The cost of vectors with large square part
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistParameters

variable {V : Type*} {height : V → ℝ} {part : V → ℕ} {L : ℝ}

def selected (B : Finset V) (part : V → ℕ) (f : ℕ → V → Prop) : Finset V :=
  B.filter fun v => f (part v) v

def sift (L : ℝ) (B : Finset V) (part : V → ℕ) (f : ℕ → V → Prop) : ℝ :=
  ∑ e ∈ cuts L, mob e.2 * block B part f e

lemma abs_bit (p : Prop) : |bit p| ≤ 1 := by
  unfold bit
  split <;> norm_num

/-- Exclusion of the exceptional vectors is performed after Möbius inversion,
so that negative coefficients cause no reversal of bracket inequalities. -/
theorem truncation {B : Finset V} {M : ℝ} (hpos : ∀ v ∈ B, 0 < part v)
    (hd : ∀ v ∈ B, ((part v).divisors.card : ℝ)^2 + 1 ≤ M) (f : ℕ → V → Prop) :
    |((selected B part f).card : ℝ) - sift L B part f| ≤
      ((B.filter (fun v => L < (part v : ℝ))).card : ℝ) * M := by
  have hc : ((selected B part f).card : ℝ) = ∑ v ∈ B, bit (f (part v) v) := by
    simp [selected, bit]
  have he : sift L B part f = ∑ v ∈ B, kernel L (part v) (fun s => bit (f s v)) := by
    simp only [sift, block, mul_sum, mul_ite, mul_zero, kernel]
    rw [sum_comm]
  rw [hc, he, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hf : ∑ v ∈ B, (if L < (part v : ℝ) then M else 0) =
      ((B.filter (fun v => L < (part v : ℝ))).card : ℝ) * M := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine le_trans (sum_le_sum fun v hv => ?_) hf.le
  split
  · have hk := kernel_bound (L := L) (hpos v hv) zero_le_one
      (f := fun s => bit (f s v)) (fun s _ => abs_bit _)
    refine (abs_sub _ _).trans ((add_le_add (abs_bit _) hk).trans ?_)
    rw [mul_one, add_comm]
    exact hd v hv
  · next hL =>
      rw [kernel_exact (hpos v hv) (le_of_not_gt hL), sub_self, abs_zero]

lemma divisor_cost {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X → ∀ t : ℕ, 0 < t → (t : ℝ) ≤ X ^ A →
      (t.divisors.card : ℝ)^2 + 1 ≤ K * X ^ (δ/8) := by
  obtain ⟨B, hB, h⟩ := BoxMoments.Pairing.divisor_subpower
    (show 0 < δ/(16*A) by positivity)
  refine ⟨B^2 + 1, by positivity, fun X hX t ht htx => ?_⟩
  have hp := zero_le_one.trans hX
  have hb := (h t ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) htx (by positivity)) (zero_le_one.trans hB))
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2
  rw [← Real.rpow_mul hp, mul_pow, ← Real.rpow_mul_natCast hp,
    show A * (δ / (16 * A)) * (2 : ℕ) = δ/8 by push_cast; field_simp; ring] at hsq
  linarith [one_le_rpow hX (show 0 ≤ δ / 8 by positivity)]

/-- Apply the box bound with a smaller exponent, reserving a second margin for
the divisor bound. The resolution is measured in powers of X. -/
theorem SquareBound.truncate (h : SquareBound height part)
    {A β δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hβ : δ ≤ β) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X → ∀ B : Finset V,
      (∀ v ∈ B, height v ≤ X ^ (β/2 + δ/4)) →
      (∀ v ∈ B, 0 < part v) → (∀ v ∈ B, (part v : ℝ) ≤ X ^ A) →
      ∀ f : ℕ → V → Prop,
      |((selected B part f).card : ℝ) - sift (X ^ δ) B part f| ≤
        K * X ^ (β - δ/4) := by
  let p := β/2 + δ/4
  have hp : 0 < p := by unfold p; linarith
  obtain ⟨K, hK, hk⟩ := h (δ / (8*p)) (by positivity)
  obtain ⟨D, hD, hd⟩ := divisor_cost hA hδ
  refine ⟨2*K*D, by positivity, fun X hX B hbox hpos hsize f => ?_⟩
  have hx : 0 < X := by linarith
  let S := B.filter fun v => X ^ δ < (part v : ℝ)
  have hs : (S.card : ℝ) ≤ K * (X ^ p) ^ (δ/(8*p)) * (1 + (X ^ p)^2 / X ^ δ) := by
    refine hk _ _ (one_le_rpow hX hp.le) (one_le_rpow hX hδ.le) S fun v hv => ?_
    exact ⟨hbox v (mem_filter.mp hv).1, (mem_filter.mp hv).2.le⟩
  rw [← Real.rpow_mul hx.le, show p * (δ / (8 * p)) = δ/8 by field_simp,
    ← Real.rpow_mul_natCast hx.le, ← Real.rpow_sub hx,
    show p * (2 : ℕ) - δ = β - δ/2 by unfold p; push_cast; ring] at hs
  have hu : (S.card : ℝ) ≤ K * X ^ (δ/8) * (2 * X ^ (β - δ/2)) := by
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [one_le_rpow hX (show 0 ≤ β - δ/2 by linarith)]
  refine (truncation (L := X ^ δ) hpos
    (fun v hv => hd X hX _ (hpos v hv) (hsize v hv)) f).trans ?_
  refine (mul_le_mul_of_nonneg_right hu (show 0 ≤ D * X ^ (δ/8) by positivity)).trans_eq ?_
  rw [show β - δ/4 = δ/8 + (β - δ/2) + δ/8 by ring,
    Real.rpow_add hx, Real.rpow_add hx]
  ring

end BeyondBox.TwistParameters
