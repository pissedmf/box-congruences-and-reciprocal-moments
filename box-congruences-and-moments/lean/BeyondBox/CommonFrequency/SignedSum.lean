module

public import BeyondBox.CommonFrequency.Signed

/-!
# A uniform envelope for all signed blocks
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q M U Q : ℕ} {D : ℝ}

def mask (d : ℕ) (i : ℕ × ℕ) : ℝ := if d ∣ i.1 then 1 else 0

theorem divisor_mask (hd : Loss q D) (hM : M ≤ q) {i : ℕ × ℕ} (hi : i.1 ∈ segmentN M) :
    ∑ d ∈ segmentN M, (d.divisors.card : ℝ) * mask d i ≤ D ^ 2 := by
  have him := mem_Icc.mp hi
  have he : (segmentN M).filter (· ∣ i.1) = i.1.divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,segmentN,mem_Icc]
    exact ⟨fun h => ⟨h.2,show i.1 ≠ 0 by omega⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 him.1,
      (Nat.le_of_dvd him.1 h.1).trans him.2⟩,h.1⟩⟩
  simp only [mask,mul_ite,mul_one,mul_zero,← sum_filter,he]
  have hv (d : ℕ) (h : d ∈ i.1.divisors) : (d.divisors.card : ℝ) ≤ D :=
    hd.small ((Nat.le_of_dvd him.1 (Nat.dvd_of_mem_divisors h)).trans (him.2.trans hM))
  refine (sum_le_sum hv).trans ?_
  rw [sum_const,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right (hd.small (him.2.trans hM)) hd.nn

theorem mask_collisions (hd : Loss q D) (hM : M ≤ q) (s : Finset (ℕ × ℕ))
    (hs : ∀ i ∈ s, i.1 ∈ segmentN M) (p : ℕ × ℕ → ZMod Q) :
    ∑ d ∈ segmentN M, (d.divisors.card : ℝ) * collisions s p (mask d) ≤
      D^2 * collisions s p (fun _ => 1) := by
  simp only [collisions,mul_sum]
  rw [sum_comm (s := segmentN M)]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm (s := segmentN M)]
  refine sum_le_sum fun j _ => ?_
  by_cases he : p i = p j
  · simpa only [he,ite_true,mul_one] using divisor_mask hd hM (hs _ hi)
  · simp [he]

variable [NeZero Q]

theorem signedMax_total (hd : Loss q D) (hM : M ≤ q) (hu : M ≤ U)
    (hprod : U*M ≤ 2*Q) (k z : ℕ) :
    ∑ b : ZMod Q, signedMax q Q z U M k b ≤
      40 * D^8 * Q * U * M * (Q.gcd k : ℝ) := by
  by_cases hm : M = 0
  · simp [hm,signedMax,segmentN]
  have hq : 0 < q := (Nat.pos_of_ne_zero hm).trans_le hM
  have hd' := hd.nn
  have hf := hd.logs (q+1) (loss_room q)
  have hb : fee (period M) ≤ D := hd.logs _ (by
    unfold period
    nlinarith [Nat.le_mul_of_pos_right q hq])
  let s := sites Q z 0 U M
  let p := invPhase Q z (k : ZMod Q)
  let F (h : ZMod (period M)) (d : ℕ) :=
    maximal s p (idx (q+1)) (loc (q+1)) (fun i => cutPhase h d i.1)
  let C := D^4 * Q * (D^2 * (20 * D * U * M * (Q.gcd k : ℝ)))
  have h1 (h : ZMod (period M)) (d : ℕ) :
      ∑ b, F h d b ≤ (D^4 * Q) * collisions s p (mask d) := by
    have hnn (i) : 0 ≤ mask d i := by unfold mask; split <;> simp
    have ht := maximal_sum s p (idx (q+1)) (loc (q+1)) (fun i => cutPhase h d i.1)
      (mask d) hnn (by intros; unfold mask; split <;> simp)
      (by intro i _; rw [cutPhase_norm]; exact le_rfl)
    rw [mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (fee_nn _) hf 4)
      (mul_nonneg (Nat.cast_nonneg _) (collisions_nn _ _ _ hnn)))
  have h2 (h : ZMod (period M)) :
      ∑ d ∈ segmentN M, (d.divisors.card : ℝ) * ∑ b, F h d b ≤ C := by
    have hv := mask_collisions hd hM s (fun _ hi => (mem_product.mp hi).1) p
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hv.trans (mul_le_mul_of_nonneg_left (upper_collisions hd hM hu hprod k z)
        (sq_nonneg _))) (by positivity : 0 ≤ D^4 * Q))
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [mul_left_comm (D^4 * (Q:ℝ))]
    exact mul_le_mul_of_nonneg_left (h1 h d) (Nat.cast_nonneg _)
  unfold signedMax
  rw [sum_comm]
  calc
    _ ≤ ∑ h : ZMod (period M), 2 * tariff h * C := by
      refine sum_le_sum fun h _ => ?_
      rw [← mul_sum,sum_comm]
      simp only [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h2 h) (mul_nonneg (by norm_num) (tariff_nonneg _))
    _ ≤ 2 * D * C := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((tariff_total _).trans hb) (by norm_num))
        (by unfold C; positivity)
    _ = _ := by unfold C; ring

end BeyondBox.CommonFrequency
