module

public import BeyondBox.HyperCompletion.Progression
public import BeyondBox.Variance.Sums

/-!
# Weighted prefix counts and endpoint majorants
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

section

section

variable {N j : ℕ} {f : ℕ → ℝ}

/-- Truncate at the last available prefix. -/
def tailWeight (N : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ := if j ≤ N then f j else 0

def layer (N : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  tailWeight N f u - tailWeight N f (u+1)

theorem layer_nonneg (hf : ∀ u ∈ segmentN N, 0 ≤ f u)
    (hm : ∀ u ∈ segmentN N, f (u+1) ≤ f u) (hj : j ∈ segmentN N) :
    0 ≤ layer N f j := by
  rw [layer, sub_nonneg, tailWeight, tailWeight, ite_eq_left (mem_Icc.mp hj).2]
  split
  · exact hm j hj
  · exact hf j hj

theorem sum_layer_ge (hj : j ∈ segmentN N) :
    ∑ u ∈ segmentN N, (if j ≤ u then layer N f u else 0) = f j := by
  have hj' := mem_Icc.mp hj
  have he : (segmentN N).filter (j ≤ ·) = Ico j (N+1) := by
    ext u
    simp only [segmentN, mem_filter, mem_Icc, mem_Ico]
    omega
  rw [← sum_filter, he]
  have h := sum_Ico_sub (tailWeight N f) (show j ≤ N+1 by omega)
  simp only [layer, sum_sub_distrib]
  rw [sum_sub_distrib, tailWeight, ite_eq_right (by omega : ¬N+1 ≤ N), tailWeight,
    ite_eq_left hj'.2] at h
  linarith

theorem sum_layer (hN : 1 ≤ N) : (∑ u ∈ segmentN N, layer N f u) = f 1 := by
  rw [← sum_layer_ge (f := f) (show 1 ∈ segmentN N from mem_Icc.mpr ⟨le_rfl, hN⟩)]
  exact sum_congr rfl fun u hu => (ite_eq_left (mem_Icc.mp hu).1).symm

theorem sum_layer_mul (N : ℕ) (f : ℕ → ℝ) :
    (∑ u ∈ segmentN N, layer N f u * (u : ℝ)) = ∑ j ∈ segmentN N, f j := by
  symm
  calc
    _ = ∑ j ∈ segmentN N, ∑ u ∈ segmentN N,
          if j ≤ u then layer N f u else 0 :=
      sum_congr rfl fun _ hj => (sum_layer_ge hj).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun u hu => ?_
      have he : (segmentN N).filter (· ≤ u) = segmentN u := by
        have h := (mem_Icc.mp hu).2
        ext j
        simp only [segmentN, mem_filter, mem_Icc]
        omega
      rw [← sum_filter, he, sum_const, segment_card, nsmul_eq_mul, mul_comm]

end

section
variable {N : ℕ} {f : ℕ → ℝ}

variable {ι : Type*} (S : Finset ι) (i j : ι → ℕ)

/-- The two-variable Abel identity in terms of positive prefix counts. -/
theorem layer_product (hi : ∀ x ∈ S, i x ∈ segmentN N)
    (hj : ∀ x ∈ S, j x ∈ segmentN N) (f : ℕ → ℝ) :
    (∑ x ∈ S, f (i x) * f (j x)) =
      ∑ u ∈ segmentN N, ∑ v ∈ segmentN N, layer N f u * layer N f v *
        ((S.filter fun x => i x ≤ u ∧ j x ≤ v).card : ℝ) := by
  have h (x : ι) (hx : x ∈ S) :
      f (i x) * f (j x) =
        ∑ u ∈ segmentN N, ∑ v ∈ segmentN N, layer N f u * layer N f v *
          (if i x ≤ u ∧ j x ≤ v then (1 : ℝ) else 0) := by
    rw [← sum_layer_ge (f := f) (hi x hx), ← sum_layer_ge (f := f) (hj x hx), sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases hu : i x ≤ u <;> by_cases hv : j x ≤ v <;> simp [hu, hv]
  rw [sum_congr rfl h]
  simp_rw [sum_comm (s := S) (t := segmentN N)]
  simp only [← mul_sum, sum_boole]

theorem layer_bound {A D : ℝ} (hN : 1 ≤ N)
    (hi : ∀ x ∈ S, i x ∈ segmentN N) (hj : ∀ x ∈ S, j x ∈ segmentN N)
    (hf : ∀ u ∈ segmentN N, 0 ≤ f u)
    (hm : ∀ u ∈ segmentN N, f (u+1) ≤ f u)
    (hb : ∀ u ∈ segmentN N, ∀ v ∈ segmentN N,
      ((S.filter fun x => i x ≤ u ∧ j x ≤ v).card : ℝ) ≤ A + D*u*v) :
    (∑ x ∈ S, f (i x) * f (j x)) ≤
      A * f 1 ^ 2 + D * (∑ j ∈ segmentN N, f j)^2 := by
  rw [layer_product S i j hi hj, ← sum_layer (f := f) hN, ← sum_layer_mul N f]
  simp only [sq, sum_mul_sum]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
  refine (mul_le_mul_of_nonneg_left (hb u hu v hv)
    (mul_nonneg (layer_nonneg hf hm hu) (layer_nonneg hf hm hv))).trans_eq ?_
  ring

end

end

section

variable {Q K : ℕ}

/-- Sign selects the distance to either endpoint of the period. -/
def index (s : Bool) (b : ZMod Q) : ℕ := (if s then b else -b).val

theorem index_mem [NeZero Q] {b : ZMod Q} (hb : b ≠ 0) (s : Bool) :
    index s b ∈ segmentN Q := by
  have h : (if s then b else -b) ≠ 0 := by split <;> simp [hb]
  exact mem_Icc.mpr ⟨ZMod.val_pos.mpr h, ZMod.val_le _⟩

def majorant (Q K j : ℕ) : ℝ := min 1 ((Q : ℝ) / j / K)

theorem majorant_nonneg (Q K j : ℕ) : 0 ≤ majorant Q K j := by
  unfold majorant
  positivity

theorem majorant_mono (Q K : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    majorant Q K (j+1) ≤ majorant Q K j := by
  refine min_le_min_left _ (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hj)
    (Nat.cast_le.mpr (Nat.le_succ _))

theorem majorant_sum (Q K : ℕ) :
    (∑ j ∈ segmentN Q, majorant Q K j) ≤
      (Q : ℝ) / K * (2 * Real.log (1 + Q)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (BeyondBox.Pairs.Variance.H_le Q) (by positivity))
  rw [BeyondBox.Pairs.Variance.H, mul_sum]
  exact sum_le_sum fun j _ => (min_le_right _ _).trans_eq (by ring)

theorem F_majorant [NeZero Q] {b : ZMod Q} (hb : b ≠ 0) (hK : 0 < K) :
    ‖F K b‖ ≤ majorant Q K (index true b) + majorant Q K (index false b) := by
  have hu : ‖F K b‖ ≤ 1 := by
    rw [F, norm_div, Complex.norm_natCast]
    exact div_le_one_of_le₀ (progression_trivial _ K) (Nat.cast_nonneg _)
  have hv : ‖F K b‖ ≤ (Q : ℝ) / b.val / K + (Q : ℝ) / (-b).val / K := by
    rw [F, norm_div, Complex.norm_natCast]
    have h : (-b).val ∈ Ico 1 Q := mem_Ico.mpr
      ⟨ZMod.val_pos.mpr (neg_ne_zero.mpr hb), ZMod.val_lt _⟩
    have : NeZero (-b) := ⟨neg_ne_zero.mpr hb⟩
    have hg := geometric h K (q := Q)
    rw [ZMod.natCast_zmod_val, weight, ← ZMod.val_neg_of_ne_zero (-b), neg_neg, add_comm] at hg
    rw [← add_div]
    exact div_le_div_of_nonneg_right hg (Nat.cast_nonneg _)
  simp only [majorant, index, Bool.false_eq_true, ite_false, ite_true]
  have hp : 0 ≤ (Q : ℝ) / b.val / K := by positivity
  have hn : 0 ≤ (Q : ℝ) / (-b).val / K := by positivity
  rcases min_choice (1 : ℝ) ((Q : ℝ)/b.val/K) with e|e <;>
    rcases min_choice (1 : ℝ) ((Q : ℝ)/(-b).val/K) with h|h <;>
      rw [e,h] <;> linarith

end

end BeyondBox.HyperCompletion
