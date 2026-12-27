module

public import BeyondBox.CommonFrequency.Completion

/-!
# Prefix-sum comparison for decreasing geometric envelopes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {N j : ℕ} {f g w : ℕ → ℝ}

theorem segment_succ (n : ℕ) (a : ℕ → ℝ) :
    ∑ j ∈ segmentN (n+1), a j = (∑ j ∈ segmentN n, a j) + a (n+1) := by
  have h : segmentN (n+1) = insert (n+1) (segmentN n) := by
    ext i
    simp only [segmentN,mem_Icc,mem_insert]
    omega
  rw [h,sum_insert (by simp [segmentN]),add_comm]

/-- A prefix inequality transfers to every nonnegative decreasing weight. -/
theorem abel (h : ∀ n ∈ segmentN N, ∑ j ∈ segmentN n, f j ≤ ∑ j ∈ segmentN n, g j)
    (hw : ∀ j ∈ segmentN N, 0 ≤ w j)
    (hm : ∀ i ∈ segmentN N, ∀ j ∈ segmentN N, i ≤ j → w j ≤ w i) :
    ∑ j ∈ segmentN N, w j * f j ≤ ∑ j ∈ segmentN N, w j * g j := by
  induction N generalizing w with
  | zero => simp [segmentN]
  | succ n ih =>
    have ha : n+1 ∈ segmentN (n+1) := mem_Icc.mpr ⟨by omega,le_rfl⟩
    have hb : segmentN n ⊆ segmentN (n+1) := Icc_subset_Icc le_rfl (Nat.le_succ _)
    have he (a : ℕ → ℝ) :
        ∑ j ∈ segmentN (n+1), w j * a j =
          ∑ j ∈ segmentN n, (w j - w (n+1)) * a j +
            w (n+1) * ∑ j ∈ segmentN (n+1), a j := by
      rw [segment_succ,segment_succ n a]
      simp only [sub_mul,sum_sub_distrib,← mul_sum]
      ring
    rw [he,he]
    refine add_le_add (ih (fun i hi => h i (hb hi)) ?_ ?_)
      (mul_le_mul_of_nonneg_left (h _ ha) (hw _ ha))
    · intro i hi
      exact sub_nonneg.mpr (hm _ (hb hi) _ ha (mem_Icc.mp (hb hi)).2)
    · intro i hi j hj hij
      exact sub_le_sub (hm i (hb hi) j (hb hj) hij) le_rfl

def damp (H T j : ℕ) : ℝ := min (H : ℝ) ((T : ℝ)/j)

theorem damp_nn (H T j : ℕ) : 0 ≤ damp H T j := by unfold damp; positivity

theorem damp_anti (H T : ℕ) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    damp H T j ≤ damp H T i := by
  unfold damp
  exact min_le_min_left _ (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by exact_mod_cast hi) (by exact_mod_cast hij))

def harmonic (N : ℕ) : ℝ := ∑ j ∈ segmentN N, (1:ℝ)/j

theorem harmonic_le (N : ℕ) : harmonic N ≤ fee N := by
  rw [harmonic,segmentN,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  push_cast
  have h := BeyondBox.Pairs.Thin.harmonic N
  rw [fee,height]
  linarith [Real.log_nonneg (show (1:ℝ) ≤ 1+N by simp)]

theorem damp_sq (H T j : ℕ) : damp H T j ^ 2 ≤ (H:ℝ) * T * (1 / (j:ℝ)) := by
  rw [sq]
  exact (mul_le_mul (min_le_left _ _) (min_le_right _ _) (damp_nn _ _ _) (Nat.cast_nonneg _))
    |>.trans_eq (by ring)

theorem damp_root (H T j : ℕ) :
    damp H T j ^ 2 * (1 / Real.sqrt j) ≤
      H * Real.sqrt (H * (T:ℝ)) * (1 / (j:ℝ)) := by
  have h : damp H T j ≤ Real.sqrt (H * (T:ℝ)) * (1 / Real.sqrt j) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,div_pow,one_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact damp_sq _ _ _
  rw [sq]
  calc
    _ ≤ H * (Real.sqrt (H * (T:ℝ)) * (1 / Real.sqrt j)) * (1 / Real.sqrt j) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (min_le_left _ _) h (damp_nn _ _ _) (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by
      rw [← mul_assoc (H:ℝ),mul_assoc ((H:ℝ)*_),← sq,div_pow,one_pow,Real.sq_sqrt (by positivity)]

end BeyondBox.CommonFrequency
