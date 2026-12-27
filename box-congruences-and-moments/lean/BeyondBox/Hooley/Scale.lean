module

public import BeyondBox.Hooley.Transfer

/-!
# Scaling and the transfer lemma for finite sets
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.Hooley

open Size

/-! ## Scaling the weighted distribution estimate -/

section

variable {X Y s : ℝ} {B : ℕ}

theorem scaled_transfer (mean : Mean) (sieve : CKPS) (hs : 0 < s) (hu : s ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ Y : ℝ, X^s ≤ Y → Y ≤ X^4 → ∀ B : ℕ, (B:ℝ) ≤ X^4 →
      ∀ χ : ℕ → ℝ, (∀ i, 0 ≤ χ i) →
      (∀ d : ℕ, 0 < d → (d:ℝ) ≤ X^s →
        |(∑ w ∈ segmentN B, if d ∣ w then χ w else 0) - Y/d| ≤ Y/X^s) →
      (∑ w ∈ segmentN B, χ w * delta w) ≤ K * Y * loss X := by
  have ha : 1 ≤ 4/s := (one_le_div hs).mpr (by linarith)
  have he : 0 < s/4 := by positivity
  obtain ⟨K,hK,h⟩ := transfer mean sieve ha he (by linarith : s/4 < 1)
  refine ⟨K*(2:ℝ)^(5/2:ℝ),by positivity,?_⟩
  filter_upwards [large_loss,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hs).eventually (eventually_ge_atTop (2:ℝ))] with X hl hx ht
  intro Y hy hy' B hb χ hχ hd
  have ht' : 2 ≤ X^s := ht
  have hx' := zero_lt_one.trans_le hx
  have hy₂ := ht'.trans hy
  have hyp : 0 < Y := by linarith
  have hB : (B:ℝ) ≤ Y^(4/s) := by
    refine hb.trans (le_trans ?_ (rpow_le_rpow (by positivity) hy (by positivity)))
    rw [← rpow_mul hx'.le,show s * (4/s) = 4 by field_simp]
    norm_num
  have hy₃ : Y^(s/4) ≤ X^s := by
    refine (rpow_le_rpow hyp.le hy' he.le).trans ?_
    rw [← rpow_natCast,← rpow_mul hx'.le]
    norm_num
    ring_nf
    exact le_rfl
  have hd' (d : ℕ) (h₁ : 0 < d) (h₂ : (d:ℝ) ≤ Y^(s/4)) :
      |(∑ w ∈ segmentN B, if d ∣ w then χ w else 0) - Y/d| ≤ Y^(1-s/4) := by
    refine (hd d h₁ (h₂.trans hy₃)).trans ?_
    rw [rpow_sub hyp,rpow_one]
    exact div_le_div_of_nonneg_left hyp.le (by positivity) hy₃
  refine (h Y hy₂ B hB χ hχ hd').trans ?_
  rw [show K * (2:ℝ)^(5/2:ℝ) * Y * loss X = K * Y * (2^(5/2:ℝ) * loss X) by ring]
  exact mul_le_mul_of_nonneg_left ((loss_mono (by linarith) hy').trans hl.2) (by positivity)

end

/-! ## Transfer of the Hooley mean to an unweighted finite set -/

section

open Sieve

variable {n : ℕ} {D Y A ξ : ℝ} {W : Finset ℕ}

/-- The divisibility count up to the prescribed level, with one absolute error term. -/
def Level (W : Finset ℕ) (Y L A : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → (d:ℝ) ≤ L →
    |((multiples W d).card:ℝ)-Y/d| ≤ A*Y/L

private theorem mass_lower (hy : 0 < Y) (hd : 3 ≤ D) (ha : 6*A ≤ D)
    (h : Level W Y (D^2) A) : D ≤ Y := by
  let d := ⌈2*D⌉₊
  have hd' : 2*D ≤ (d:ℝ) := Nat.le_ceil _
  have hu : (d:ℝ) ≤ 3*D :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*D)).le.trans (by linarith)
  have hp : 0 < (d:ℝ) := by linarith
  have hD : 0 < D := by linarith
  have he : A*Y/D^2 ≤ (Y/d)/2 := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    have h' : 2*A*d ≤ D^2 := by
      nlinarith [mul_le_mul_of_nonneg_right ha hp.le,mul_le_mul_of_nonneg_right hu hD.le]
    nlinarith [mul_le_mul_of_nonneg_right h' hy.le]
  have hh := abs_le.mp ((h d (by exact_mod_cast hp) (by nlinarith)).trans he)
  have hc : 0 < ((multiples W d).card:ℝ) := by linarith [div_pos hy hp]
  have hc' : 1 ≤ ((multiples W d).card:ℝ) := by
    exact_mod_cast (show 1 ≤ (multiples W d).card from Nat.cast_pos.mp hc)
  have eh : 1 ≤ 2*Y/d := by
    rw [mul_div_assoc]
    linarith
  rw [le_div_iff₀ hp] at eh
  linarith

private theorem error_small (hy : 0 < Y) (hd : 3 ≤ D) (ha : 6*A ≤ D) :
    A*Y/D^2 ≤ Y/D := by
  have hD : 0 < D := by linarith
  rw [sq,div_mul_eq_div_div,div_le_div_iff_of_pos_right hD,div_le_iff₀ hD]
  rw [mul_comm Y D]
  exact mul_le_mul_of_nonneg_right (by linarith) hy.le

private theorem mass_upper (hy : 0 < Y) (hd : 3 ≤ D) (ha : 6*A ≤ D)
    (h : Level W Y (D^2) A) : Y ≤ 2 * W.card := by
  have hh := h 1 one_pos (by rw [Nat.cast_one]; nlinarith)
  have he : A*Y/D^2 ≤ Y/2 := (error_small hy hd ha).trans
    (div_le_div_of_nonneg_left hy.le (by norm_num) (by linarith))
  have hm : multiples W 1 = W := by ext; simp [multiples]
  rw [hm,Nat.cast_one,div_one] at hh
  linarith [(abs_le.mp hh).1]

/-- The transfer lemma of B08, including automatic lower and upper bounds for the
nominal mass from the integer counts. -/
theorem transfer_delta (mean : Mean) (sieve : CKPS) (hξ : 0 < ξ) (hs : ξ < 1) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ W : Finset ℕ, W ⊆ segmentN (n^3) →
      ∀ Y : ℝ, 0 < Y → Level W Y ((n:ℝ)^ξ) A →
      (∑ w ∈ W, delta w) ≤ K * Y * loss n := by
  have hp := half_pos hξ
  obtain ⟨K,hK,h⟩ := scaled_transfer mean sieve hp (by linarith)
  refine ⟨K,hK,?_⟩
  have hT := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ht := (tendsto_rpow_atTop hp).comp hT
  filter_upwards [hT.eventually h,hT.eventually (eventually_ge_atTop (2:ℝ)),
    ht.eventually (eventually_ge_atTop (3:ℝ)),ht.eventually (eventually_ge_atTop (6*A))]
    with n he hn hd ha W hw Y hy hl
  let D := (n:ℝ)^(ξ/2)
  change 3 ≤ D at hd
  change 6*A ≤ D at ha
  change 2 ≤ (n:ℝ) at hn
  have hn' : 1 ≤ (n:ℝ) := by linarith
  have hp' : 0 < (n:ℝ) := by linarith
  have hh : D^2 = (n:ℝ)^ξ := by
    unfold D
    rw [← rpow_two,← rpow_mul hp'.le,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [← hh] at hl
  have hY := mass_lower hy hd ha hl
  have hz : Y ≤ (n:ℝ)^4 := by
    have hW := card_le_card hw
    rw [segment_card] at hW
    calc
      Y ≤ 2*(W.card:ℝ) := mass_upper hy hd ha hl
      _ ≤ (n:ℝ)*(n:ℝ)^3 := mul_le_mul hn (by exact_mod_cast hW) (by positivity) hp'.le
      _ = _ := by ring
  let χ (w : ℕ) : ℝ := if w ∈ W then 1 else 0
  have hs' : (segmentN (n^3)).filter (· ∈ W) = W := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr hw]
  have hm (d : ℕ) : (∑ w ∈ segmentN (n^3), if d ∣ w then χ w else 0) =
      ((multiples W d).card:ℝ) := by
    rw [← sum_filter]
    simp only [χ,sum_boole,multiples]
    rw [filter_comm,hs']
  have hb : ((n^3:ℕ):ℝ) ≤ (n:ℝ)^4 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ hn' (by norm_num)
  have hv := he Y hY hz _ hb χ (fun i => by unfold χ; split <;> simp)
    (fun d hd' hd'' => by
      rw [hm]
      exact (hl d hd' (hd''.trans (by change D ≤ D^2; nlinarith))).trans
        (error_small hy hd ha))
  simp only [χ,ite_mul,one_mul,zero_mul,← sum_filter,hs'] at hv
  exact hv

end

end BeyondBox.Hooley
