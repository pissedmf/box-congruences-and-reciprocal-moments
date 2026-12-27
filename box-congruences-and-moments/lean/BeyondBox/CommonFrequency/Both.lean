module

public import BeyondBox.CommonFrequency.Reduce
public import BeyondBox.CommonFrequency.Peaks

/-!
# Both signs of the reduced frequency and the shared packet
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {Q T d L H : ℕ} [NeZero T]

def onUnits (f : ZMod T → ℝ) (b : ZMod T) (j : ℕ) : ℝ :=
  if IsUnit (b * (j : ZMod T)) then f (b * j) else 0

theorem onUnits_nn {f : ZMod T → ℝ} (hf : ∀ t, 0 ≤ f t) (b : ZMod T) (j : ℕ) :
    0 ≤ onUnits f b j := by
  unfold onUnits
  split
  · exact hf _
  · exact le_rfl

theorem onUnits_reflect {f : ZMod T → ℝ} (he : ∀ t, f (-t) = f t)
    (b : ZMod T) {j : ℕ} (hj : j < T) :
    onUnits f b (T-j) = onUnits f b j := by
  simp only [onUnits,Nat.cast_sub hj.le,ZMod.natCast_self,zero_sub,mul_neg,IsUnit.neg_iff,he]

theorem signs {f : ZMod T → ℝ} (hf : ∀ t, 0 ≤ f t) (he : ∀ t, f (-t) = f t)
    (b : ZMod T) (hL : L ≤ H) :
    ∑ j ∈ Ico 1 T, ‖progression (j : ZMod T) L‖^2 * onUnits f b j ≤
      4 * ∑ j ∈ segmentN T, damp H T j ^ 2 * onUnits f b j := by
  let g (j : ℕ) := damp H T j ^ 2 * onUnits f b j
  have hs (j : ℕ) (hj : j ∈ Ico 1 T) :
      ‖progression (j : ZMod T) L‖^2 * onUnits f b j ≤ 2*(g j + g (T-j)) := by
    have hv := ZMod.val_natCast_of_lt (mem_Ico.mp hj).2
    have hn : (j : ZMod T) ≠ 0 := by
      intro e
      rw [e,ZMod.val_zero] at hv
      have := (mem_Ico.mp hj).1
      omega
    have ht := two_ends (j : ZMod T) (by rwa [hv]) hL
    rw [ZMod.neg_val,ite_eq_right hn,hv] at ht
    unfold g
    rw [onUnits_reflect he b (mem_Ico.mp hj).2,← add_mul,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (onUnits_nn hf _ _)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,
      sq_nonneg (damp H T j - damp H T (T-j))]
  have hi (j) (hj : j ∈ Ico 1 T) : T-j ∈ Ico 1 T ∧ T-(T-j) = j := by
    have := mem_Ico.mp hj
    exact ⟨mem_Ico.mpr (by omega),by omega⟩
  have hswap : ∑ j ∈ Ico 1 T, g (T-j) = ∑ j ∈ Ico 1 T, g j :=
    sum_bij' (fun j _ => T-j) (fun j _ => T-j) (fun _ h => (hi _ h).1)
      (fun _ h => (hi _ h).1) (fun _ h => (hi _ h).2)
      (fun _ h => (hi _ h).2) (fun _ _ => rfl)
  refine (sum_le_sum hs).trans ?_
  rw [← mul_sum,sum_add_distrib,hswap]
  have hsub : Ico 1 T ⊆ segmentN T :=
    fun _ h => mem_Icc.mpr ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2.le⟩
  have hm : ∑ j ∈ Ico 1 T, g j ≤ ∑ j ∈ segmentN T, g j :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (sq_nonneg _) (onUnits_nn hf _ _)
  change _ ≤ 4 * ∑ j ∈ segmentN T, g j
  linarith only [hm]

/-- The zero value at `T = 1` removes the constant Fourier coefficient. -/
def bundle (Q T z U M H a : ℕ) : ℝ :=
  if h : 1 < T then
    have : NeZero T := ⟨by omega⟩
    4 * ∑ j ∈ segmentN T, damp H T j ^ 2 *
      onUnits (peak Q z U M) (a : ZMod T)⁻¹ j
  else 0

variable [NeZero Q]

theorem reduced_packet {l u m U M : ℕ} (h : Q = d*T) (a z : ℕ) (ha : a.Coprime Q)
    (hl : l ≤ u) (hu : u ≤ U) (hm : m ≤ M) (hL : L ≤ H) :
    ∑ j ∈ Ico 1 T, (if j.Coprime T then
      ‖progression ((d*j : ℕ) : ZMod Q) L‖^2 *
        ‖sound (sites Q z l u m) z (a : ZMod Q)⁻¹ (↑(d*j : ℕ))‖^2 else 0) ≤
    bundle Q T z U M H a := by
  unfold bundle
  split
  · have ht : T ∣ Q := by rw [h]; exact dvd_mul_left _ _
    have ha' : IsUnit (a : ZMod T)⁻¹ :=
      isUnit_of_mul_isUnit_right (x := (a : ZMod T)) (by
        rw [ZMod.coe_mul_inv_eq_one _ (ha.coprime_dvd_right ht)]
        exact isUnit_one)
    refine le_trans ?_ (signs (peak_nonneg _ _ _ _) (peak_neg _ _ _ _) _ hL)
    refine sum_le_sum fun j _ => ?_
    split
    · rename_i hj
      rw [onUnits,ite_eq_left (ha'.mul ((ZMod.isUnit_iff_coprime j T).mpr hj))]
      exact reduced_cost h a z j ha hl hu hm _
    · exact mul_nonneg (sq_nonneg _) (onUnits_nn (peak_nonneg _ _ _ _) _ _)
  · rename_i ht
    simp [Ico_eq_empty_of_le (not_lt.mp ht)]

theorem bundle_bound {l u m U M : ℕ} (a z : ℕ) (ha : a.Coprime Q)
    (hl : l ≤ u) (hu : u ≤ U) (hm : m ≤ M) (hL : L ≤ H) :
    variance (occupancy (sites Q z l u m) z (a : ZMod Q)⁻¹)
      (((sites Q z l u m).card : ℝ)/Q) L ≤
      (∑ d ∈ Q.divisors, bundle Q (Q/d) z U M H a) / (Q : ℝ)^2 := by
  rw [class_energy,sum_nonzero,group_frequencies]
  refine div_le_div_of_nonneg_right (sum_le_sum fun d hd => ?_) (sq_nonneg _)
  have hv := Nat.dvd_of_mem_divisors hd
  have : NeZero (Q/d) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos Q) hv)
    (Nat.pos_of_mem_divisors hd)).ne'⟩
  exact reduced_packet (Nat.mul_div_cancel' hv).symm a z ha hl hu hm hL

end BeyondBox.CommonFrequency
