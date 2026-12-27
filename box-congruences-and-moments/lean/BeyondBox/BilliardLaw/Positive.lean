module

public import BeyondBox.BilliardLaw.Moments
public import BeyondBox.BilliardLaw.Weights

/-!
# A quantitative lower bound for the limsup set
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory
open scoped ENNReal

private theorem positive_calc {D U S F M V : ℝ} (hD : 0 < D) (hU : 0 < U) (hS : 0 < S)
    (hF : D * S / 2 ≤ F) (hM : M ≤ U * S ^ 2)
    (h : 2 * (2 * U * S / D) * F - M ≤ (2 * U * S / D) ^ 2 * V) :
    D ^ 2 / (4 * U) ≤ V := by
  have h₁ := mul_le_mul_of_nonneg_left hF (show 0 ≤ 2 * (2 * U * S / D) by positivity)
  have h₂ : 2 * (2 * U * S / D) * (D * S / 2) = 2 * U * S ^ 2 := by field_simp
  rw [h₂] at h₁
  have h₃ : U * S ^ 2 ≤ (2 * U * S / D) ^ 2 * V := by linarith
  refine le_of_mul_le_mul_left ?_ (show 0 < (2 * U * S / D) ^ 2 by positivity)
  exact (le_of_eq (by field_simp; norm_num : (2 * U * S / D) ^ 2 * (D ^ 2 / (4 * U)) =
    U * S ^ 2)).trans h₃

theorem moment_upper {w : ℕ → ℝ} (hw : Antitone w) (hw₀ : ∀ i, 0 ≤ w i)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) {U : ℝ} (hU : 0 < U)
    {E : ℕ → Set ℝ} {I J : ℕ} (hJ : 1 ≤ ∑ i ∈ range J, w i)
    (hb : ∀ i ≥ I, ∀ j ≥ I, volume.real (E i ∩ E j) ≤ U * boundTerm w q i j) :
    ∑ i ∈ Ico I J, ∑ j ∈ Ico I J, volume.real (E i ∩ E j) ≤
      U * (2 * (1 - q)⁻¹ + 8) * (∑ i ∈ range J, w i) ^ 2 := by
  have hs : Ico I J ⊆ range J := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  have hn (i j : ℕ) := mul_nonneg hU.le (term_nonneg hw₀ hq i j)
  have hup (i : ℕ) (hi : i ∈ Ico I J) :
      ∑ j ∈ Ico I J, volume.real (E i ∩ E j) ≤ ∑ j ∈ range J, U * boundTerm w q i j :=
    (sum_le_sum fun j hj => hb i (mem_Ico.mp hi).1 j (mem_Ico.mp hj).1).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hn i j))
  refine (sum_le_sum hup).trans ((sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => sum_nonneg fun j _ => hn i j)).trans ?_)
  simp_rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (pair_sum hw hw₀ hq hq' J) hU.le).trans ?_
  have hpos : 0 < 1 - q := by linarith
  have hsq := show ∑ i ∈ range J, w i ≤ (∑ i ∈ range J, w i) ^ 2 by nlinarith
  linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ U * (2 * (1-q)⁻¹) by positivity)]

theorem recurring_lower {E : ℕ → Set ℝ} {w : ℕ → ℝ} {K : Set ℝ} {i₀ : ℕ}
    {D U q : ℝ} (hD : 0 < D) (hU : 0 < U) (hq : 0 < q) (hq' : q < 1)
    (hK : volume K ≠ ⊤) (hm : ∀ i, MeasurableSet (E i)) (hs : ∀ i ≥ i₀, E i ⊆ K)
    (hw : Antitone w) (hw₀ : ∀ i, 0 ≤ w i) (hdiv : ¬ Summable w)
    (hl : ∀ i ≥ i₀, D * w i ≤ volume.real (E i))
    (hb : ∀ i ≥ i₀, ∀ j ≥ i₀, volume.real (E i ∩ E j) ≤ U * boundTerm w q i j) :
    ENNReal.ofReal (D ^ 2 / (4 * (U * (2 * (1 - q)⁻¹ + 8)))) ≤ volume (recurring E) := by
  let V := U * (2 * (1 - q)⁻¹ + 8)
  have hV : 0 < V := by have := sub_pos.mpr hq'; unfold V; positivity
  let A := fun N => ⋃ i ≥ N, E i
  have hmA (N : ℕ) : MeasurableSet (A N) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hm _
  have ha : Antitone A := by
    intro i j hij x hx
    obtain ⟨k,hk,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨k,hij.trans hk,hx⟩
  have hsA : A i₀ ⊆ K := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := Set.mem_iUnion₂.mp hx
    exact hs k hk hx
  refine descending_lower hmA ha hK
    ((eventually_ge_atTop i₀).mono fun i hi => (ha hi).trans hsA) ?_
  intro N
  let I := max N i₀
  have hIt : i₀ ≤ I := le_max_right _ _
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hw₀).mp hdiv
  obtain ⟨J,hJ,h₁,h₂⟩ := ((eventually_ge_atTop I).and <|
    (ht.eventually_ge_atTop 1).and <| ht.eventually_ge_atTop (2 * ∑ i ∈ range I, w i)).exists
  let S := ∑ i ∈ range J, w i
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one h₁
  have hf (i : ℕ) (hi : i ∈ Ico I J) : volume (E i) ≠ ⊤ :=
    measure_ne_top_of_subset (hs i (hIt.trans (mem_Ico.mp hi).1)) hK
  have hF : D * S / 2 ≤ ∑ i ∈ Ico I J, volume.real (E i) := by
    refine le_trans ?_ (sum_le_sum fun i hi => hl i (hIt.trans (mem_Ico.mp hi).1))
    rw [← mul_sum, sum_Ico_eq_sub _ hJ]
    unfold S
    linarith [mul_le_mul_of_nonneg_left h₂ hD.le]
  have hM := moment_upper hw hw₀ hq hq' hU h₁
    (I := I) (E := E) (fun i hi j hj => hb i (hIt.trans hi) j (hIt.trans hj))
  have hlow := positive_calc hD hV hS hF hM (moment_lower E (Ico I J)
    (fun _ _ => hm _) hf (2 * V * S / D))
  have hsub : (⋃ i ∈ Ico I J, E i) ⊆ A N := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i,(le_max_left _ _).trans (mem_Ico.mp hi).1,hx⟩
  refine (ENNReal.ofReal_le_ofReal hlow).trans ?_
  rw [measureReal_def]
  exact ENNReal.ofReal_toReal_le.trans (measure_mono hsub)

end BeyondBox.BilliardLaw
