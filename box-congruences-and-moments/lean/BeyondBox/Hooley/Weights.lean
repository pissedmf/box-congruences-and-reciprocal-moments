module

public import BeyondBox.Hooley.Delta
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Harmonic weights for products in a square
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.Hooley

open Size

/-- A logarithmic weight expressed exactly as a positive combination of initial intervals. -/
def weight (B w : ℕ) : ℝ :=
  1 + ∑ k ∈ segmentN B, if w ≤ k then (k:ℝ)⁻¹ else 0

theorem weight_nonneg (B w : ℕ) : 0 ≤ weight B w := by
  unfold weight
  exact add_nonneg zero_le_one (sum_nonneg fun k _ => by split <;> positivity)

theorem weight_sum (B : ℕ) (f : ℕ → ℝ) :
    ∑ w ∈ segmentN B, weight B w * f w =
    (∑ w ∈ segmentN B, f w) + ∑ k ∈ segmentN B, (∑ w ∈ segmentN k, f w) / k := by
  simp only [weight,add_mul,one_mul,sum_add_distrib,sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have he : (segmentN B).filter (· ≤ k) = segmentN k := by
    ext w
    rw [mem_filter,segmentN,segmentN,mem_Icc,mem_Icc]
    have := (mem_Icc.mp hk).2
    omega
  simp only [ite_mul,zero_mul,← sum_filter,he,← mul_sum,div_eq_mul_inv]
  rw [mul_comm]

theorem weight_log {B w : ℕ} (hw : w ∈ segmentN B) :
    1 + (log B - log w) ≤ weight B w := by
  obtain ⟨hp,hb⟩ := mem_Icc.mp hw
  unfold weight
  refine add_le_add le_rfl ?_
  rw [← sum_Ico_sub (fun j : ℕ => log j) hb]
  refine le_trans (b := ∑ j ∈ Ico w B, (j:ℝ)⁻¹) (sum_le_sum ?_) ?_
  · intro j hj
    have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from hp.trans (mem_Ico.mp hj).1)
    have h := log_le_sub_one_of_pos (show 0 < ((j:ℝ)+1)/j by positivity)
    rw [log_div (by positivity) hj'.ne',add_div,div_self hj'.ne',one_div] at h
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
  intro i hi
  obtain ⟨hw,hB⟩ := mem_Ico.mp hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.trans hw,hB.le⟩,hw⟩

open Arc Sieve

def selected (r : ℚ) (u l : ℝ) (B w : ℕ) : ℝ :=
  if inside r u l w then weight B w else 0

theorem selected_nn (r : ℚ) (u l : ℝ) (B w : ℕ) : 0 ≤ selected r u l B w := by
  unfold selected
  split
  · exact weight_nonneg _ _
  · exact le_rfl

theorem selected_sum (r : ℚ) (u l : ℝ) (B d : ℕ) :
    (∑ w ∈ segmentN B, if d ∣ w then selected r u l B w else 0) =
    ((multiples (hits r u l B) d).card:ℝ) +
      ∑ k ∈ segmentN B, ((multiples (hits r u l k) d).card:ℝ) / k := by
  let f (w : ℕ) : ℝ := if inside r u l w ∧ d ∣ w then 1 else 0
  have he (k : ℕ) : (∑ w ∈ segmentN k, f w) = ((multiples (hits r u l k) d).card:ℝ) := by
    simp only [f,sum_boole,multiples,hits,filter_filter]
  simp_rw [← he]
  rw [← weight_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [selected,f]
  split_ifs <;> simp_all

theorem selected_progression (r : ℚ) (u : ℝ) {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1)
    (B : ℕ) {d : ℕ} (hd : 0 < d) :
    |(∑ w ∈ segmentN B, if d ∣ w then selected r u l B w else 0) - 2*B*l/d| ≤
      (4 + 3*B/r.den + r.den*l) * (2 + log B) := by
  let F (k : ℕ) := ((multiples (hits r u l k) d).card:ℝ)
  let E := 4 + 3*B/r.den + r.den*l
  have hp : 0 ≤ E := by unfold E; positivity
  have h (k : ℕ) (hk : k ≤ B) : |F k - k*l/d| ≤ E := by
    have he := Arc.progression r u (Nat.cast_nonneg k) hl hu d hd
    rw [Nat.floor_natCast] at he
    exact he.trans (by unfold E; gcongr)
  have ht : |∑ k ∈ segmentN B, (F k / k - l/d)| ≤ E * (1 + log B) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ k ∈ segmentN B, E * (k:ℝ)⁻¹) (sum_le_sum ?_) ?_
    · intro k hk
      have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from (mem_Icc.mp hk).1)
      rw [show F k / k - l/d = (F k - k*l/d)/k by field_simp,abs_div,
        abs_of_pos hk',← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (h _ (mem_Icc.mp hk).2) hk'.le
    rw [← mul_sum]
    have hh := harmonic_le_one_add_log B
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    exact mul_le_mul_of_nonneg_left hh hp
  rw [sum_sub_distrib,sum_const,segment_card,nsmul_eq_mul] at ht
  rw [selected_sum]
  change |F B + (∑ k ∈ segmentN B, F k / k) - 2*B*l/d| ≤ E * _
  rw [abs_le] at ht ⊢
  have hs := abs_le.mp (h B le_rfl)
  simp only [div_eq_mul_inv] at ht hs ⊢
  constructor <;> linarith only [hs.1,hs.2,ht.1,ht.2]

end BeyondBox.Hooley
