module

public import BeyondBox.CommonFrequency.Mix
public import BeyondBox.CommonFrequency.Both

/-!
# Comparison of the two multiplier averages after summing the frequencies
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q T Q U M H : ℕ} {D P W : ℝ} [NeZero T] [NeZero q]

omit [NeZero q] in
theorem bundle_eq (hT : 1 < T) (A : Finset ℕ) (Q z U M H : ℕ) :
    ∑ a ∈ A, bundle Q T z U M H a =
      4 * ∑ j ∈ segmentN T, damp H T j ^ 2 *
        packet A (fun a => (a : ZMod T)⁻¹) (peak Q z U M) j := by
  simp only [bundle,dite_eq_left hT,← mul_sum]
  rw [sum_comm (s := A)]
  simp only [packet,mul_sum,onUnits]

omit [NeZero q] [NeZero T] in
theorem fee_bound (hd : Loss q D) (hT : T ≤ q) : harmonic T ≤ D :=
  (harmonic_le _).trans (hd.logs _ (hT.trans ((Nat.le_succ _).trans (loss_room q))))

theorem bundle_mixed (hd : Loss q D) (hχ : CharBound q D) (hT : T ∣ q) (hT' : 1 < T)
    {A : Finset ℕ} (ha : Reduced q A) (Z H : ℕ)
    (hp : ∑ t : ZMod T, peak Q Z U M t ≤ P) (hw : 0 ≤ W)
    (hc : ∀ t : ZMod T, IsUnit t → peak Q Z U M t ≤ W) :
    ∑ a ∈ A, bundle Q T Z U M H a ≤
      4*D^2*H*(P*A.card + Real.sqrt (H*W*P*q*A.card)) := by
  have hq := Nat.le_of_dvd (NeZero.pos q) hT
  have hn := hd.nn
  have hP := (sum_nonneg fun _ _ => peak_nonneg _ _ _ _ _).trans hp
  have ht : (0:ℝ) < T := by exact_mod_cast NeZero.pos T
  have hφ : (0:ℝ) < T.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos T)
  let m := ((q/T : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have h₁ (X) (hX : X ∈ segmentN T) :
      ∑ j ∈ segmentN X, packet A (fun a => (a : ZMod T)⁻¹) (peak Q Z U M) j ≤
        0+P*A.card/T.totient*X + (D*Real.sqrt (W*P*(m*A.card)))*Real.sqrt X := by
    rw [zero_add]
    exact mixing hχ hn hT A _ hm hw (fun t _ => inverse_multiplicity hT ha t)
      (peak_nonneg _ _ _ _) hc hp (mem_Icc.mp hX).2
  rw [bundle_eq hT']
  refine (mul_le_mul_of_nonneg_left
    (mixed_prefix H T (by positivity) (by positivity) le_rfl h₁)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [mul_zero,zero_add]
  have hx := BeyondBox.MultiplierMoment.totient_lower (hd.small hq) (NeZero.pos T)
  have he : (H:ℝ)*T*(P*A.card/T.totient) ≤ (H:ℝ)*D*(P*A.card) := by
    rw [← mul_div_assoc,div_le_iff₀ hφ]
    convert mul_le_mul_of_nonneg_right hx
      (show (0:ℝ) ≤ H*P*A.card by positivity) using 1 <;> ring
  have he' : Real.sqrt (H*(T:ℝ)) * Real.sqrt (W*P*(m*A.card)) =
      Real.sqrt (H*W*P*q*A.card) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    unfold m
    rw [Nat.cast_div hT ht.ne']
    field_simp
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (fee_bound hd hq) (by positivity))
      (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [show (H:ℝ)*Real.sqrt (H*(T:ℝ))*(D*Real.sqrt (W*P*(m*A.card))) =
    (H:ℝ)*D*Real.sqrt (H*W*P*q*A.card) by rw [← he']; ring]
  linarith only [mul_le_mul_of_nonneg_right he hn]

end BeyondBox.CommonFrequency
