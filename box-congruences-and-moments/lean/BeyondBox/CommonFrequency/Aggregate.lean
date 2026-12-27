module

public import BeyondBox.CommonFrequency.Lines
public import BeyondBox.CommonFrequency.Maximal

/-!
# Summing translated collisions over the two target indices
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {T U M : ℕ} {D : ℝ}

theorem gcd_row {j : ℕ} (hj : 0 < j) :
    ∑ l ∈ segmentN j, (j.gcd l : ℝ) ≤ (j.divisors.card : ℝ) * j := by
  have h (l : ℕ) (_ : l ∈ segmentN j) : (j.gcd l : ℝ) ≤
      ∑ d ∈ j.divisors, if d ∣ l then (d : ℝ) else 0 := by
    have h := single_le_sum (s := j.divisors)
      (f := fun d => if d ∣ l then (d : ℝ) else 0)
      (fun d _ => by split <;> positivity)
      (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left j l,hj.ne'⟩)
    rwa [ite_eq_left (Nat.gcd_dvd_right j l)] at h
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  have hd (d : ℕ) (hd : d ∈ j.divisors) :
      (∑ l ∈ segmentN j, if d ∣ l then (d : ℝ) else 0) ≤ (j : ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change (((BeyondBox.Pairs.Sieve.multiples (segmentN j) d).card : ℝ) * d ≤ j)
    rw [multiple_count]
    exact_mod_cast Nat.div_mul_le_self j d
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hd

variable [NeZero T]

theorem line_row (z : ZMod T) {j : ℕ} (hj : j ∈ segmentN M) (hU : M ≤ U)
    (hD : (j.divisors.card : ℝ) ≤ D) :
    ∑ l ∈ segmentN j, ((lines T U j l z).card : ℝ) ≤
      D * (2 * U + 4 * U ^ 2 * M / (T : ℝ)) := by
  obtain ⟨hj',hjM⟩ := mem_Icc.mp hj
  have ht : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hp : (0 : ℝ) < j := by exact_mod_cast hj'
  have hD' := (Nat.cast_nonneg _).trans hD
  refine (sum_le_sum (s := segmentN j) fun l hl =>
    line_cost z hj' (mem_Icc.mp hl).2 (hjM.trans hU)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((gcd_row hj').trans
    (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))) (by positivity)).trans ?_
  calc
    _ = D * (2 * U + 4 * U ^ 2 * j / (T : ℝ)) := by field_simp
    _ ≤ _ := by gcongr

omit [NeZero T] in
theorem lines_symm (z : ZMod T) (j l : ℕ) :
    (lines T U j l z).card = (lines T U l j z).card := by
  refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_
    (by intros; rfl) (by intros; rfl)
  all_goals
    intro p hp
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hs).symm,he.symm⟩

theorem lines_sum (z : ZMod T) (hU : M ≤ U) (hD : ∀ j ∈ segmentN M,
    (j.divisors.card : ℝ) ≤ D) :
    ∑ j ∈ segmentN M, ∑ l ∈ segmentN M, ((lines T U j l z).card : ℝ) ≤
      2 * M * (D * (2 * U + 4 * U ^ 2 * M / (T : ℝ))) := by
  let F (j l : ℕ) := if l ≤ j then ((lines T U j l z).card : ℝ) else 0
  have hle (j l : ℕ) : ((lines T U j l z).card : ℝ) ≤ F j l + F l j := by
    unfold F
    rw [lines_symm (U := U) z l j]
    split_ifs <;> first | omega | simp
  have he (j : ℕ) (hj : j ∈ segmentN M) : (segmentN M).filter (· ≤ j) = segmentN j := by
    have := (mem_Icc.mp hj).2
    ext i
    simp only [segmentN,mem_Icc,mem_filter]
    omega
  have hr (j : ℕ) (hj : j ∈ segmentN M) : ∑ l ∈ segmentN M, F j l ≤
      D * (2 * U + 4 * U ^ 2 * M / (T : ℝ)) := by
    unfold F
    rw [← sum_filter,he j hj]
    exact line_row z hj hU (hD j hj)
  refine (sum_le_sum fun j _ => sum_le_sum fun l _ => hle j l).trans ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun j l => F l j)]
  have h := sum_le_sum hr
  rw [sum_const,nsmul_eq_mul,segment_card] at h
  linarith only [h]

/-- The only input on the phase map is the implication forced by a
collision. It may live on a larger modulus than the reduced congruence. -/
theorem translated_collisions {Q : ℕ} (z : ZMod T) (s : Finset (ℕ × ℕ))
    (p : ℕ × ℕ → ZMod Q) (hs : s ⊆ segmentN M ×ˢ segmentN U)
    (hp : ∀ i ∈ s, ∀ j ∈ s, p i = p j →
      (i.1 : ZMod T) * (z + j.2) = (j.1 : ZMod T) * (z + i.2))
    (hU : M ≤ U) (hD : ∀ j ∈ segmentN M, (j.divisors.card : ℝ) ≤ D) :
    collisions s p (fun _ => 1) ≤
      2 * M * (D * (2 * U + 4 * U ^ 2 * M / (T : ℝ))) := by
  let A := segmentN M ×ˢ segmentN U
  let F (i j : ℕ × ℕ) : ℝ :=
    if (i.1 : ZMod T) * (z + j.2) = (j.1 : ZMod T) * (z + i.2) then 1 else 0
  have fn (i j) : 0 ≤ F i j := by unfold F; split <;> simp
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, F i j := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      split
      · rename_i he
        simp [F,hp i hi j hj he]
      · exact fn _ _
    _ ≤ ∑ i ∈ A, ∑ j ∈ A, F i j := by
      exact (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hs
        (fun j _ _ => fn i j)).trans (sum_le_sum_of_subset_of_nonneg hs
          (fun i _ _ => sum_nonneg fun j _ => fn i j))
    _ = ∑ j ∈ segmentN M, ∑ l ∈ segmentN M, ((lines T U j l z).card : ℝ) := by
      simp only [A,sum_product]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [lines,← sum_boole,sum_product]
    _ ≤ _ := lines_sum z hU hD

end BeyondBox.CommonFrequency
