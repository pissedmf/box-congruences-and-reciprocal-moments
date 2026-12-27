module

public import BeyondBox.BranchFactors.Diagonal

/-!
# Packing dyadic height intervals without asymptotic loss
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BranchFactors

variable {τ : Type*} {h W : τ → ℝ} {P Q b η : ℝ}

/-- Charge the lowest nonempty dyadic interval first. Its removal
decreases the logarithmic interval budget by at least one. -/
theorem pack_log (_hp : 1 ≤ P) (hb : 0 ≤ b) (S : Finset τ) (hu : ∀ t ∈ S, h t ≤ P)
    (block : ∀ H : ℝ, 1 ≤ H → H ≤ P → ∀ U ⊆ S,
      (∀ t ∈ U, H ≤ h t ∧ h t < 2 * H) → (U.card : ℝ) ≤ b)
    (hq : 1 ≤ Q) (hqp : Q ≤ P) (hl : ∀ t ∈ S, Q ≤ h t) :
    (S.card : ℝ) ≤ (1 + (log P - log Q) / log 2) * b := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  induction S using Finset.strongInductionOn generalizing Q with
  | _ S ih =>
    have h0 : 0 < Q := by linarith
    have hlog : 0 ≤ (log P - log Q) / log 2 :=
      div_nonneg (sub_nonneg.mpr (log_le_log h0 hqp)) h₂.le
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simpa using mul_nonneg (add_nonneg zero_le_one hlog) hb
    obtain ⟨x,hx,hmin⟩ := exists_min_image S h hne
    let U := S.filter fun t => h t < 2*h x
    let V := S.filter fun t => ¬ h t < 2*h x
    have hQ := hl x hx
    have hx' := hu x hx
    have hX : 0 < h x := by linarith
    have hU : (U.card:ℝ) ≤ b := block (h x) (hq.trans hQ) hx' U (filter_subset _ _)
      (fun t ht => ⟨hmin t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩)
    have hV : (V.card:ℝ) ≤ (log P - log Q) / log 2 * b := by
      rcases V.eq_empty_or_nonempty with hv|⟨y,hy⟩
      · rw [hv,card_empty,Nat.cast_zero]
        exact mul_nonneg hlog hb
      have hvs : V ⊂ S := ⟨filter_subset _ _,fun he =>
        (mem_filter.mp (he hx)).2 (by linarith)⟩
      have hl' : ∀ t ∈ V, 2*h x ≤ h t :=
        fun _ ht => le_of_not_gt (mem_filter.mp ht).2
      refine (ih V hvs (fun t ht => hu t (hvs.1 ht))
        (fun H he hd Z hz => block H he hd Z (hz.trans hvs.1))
        (by linarith : 1 ≤ 2*h x) ((hl' _ hy).trans (hu _ (hvs.1 hy))) hl').trans ?_
      apply mul_le_mul_of_nonneg_right _ hb
      rw [log_mul (by norm_num) hX.ne',← div_self h₂.ne',← add_div]
      exact div_le_div_of_nonneg_right (by linarith [log_le_log h0 hQ]) h₂.le
    have hcard : (S.card:ℝ) = U.card + (V.card:ℝ) := by
      exact_mod_cast (card_filter_add_card_filter_not (s := S) (fun t => h t < 2*h x)).symm
    rw [hcard,add_mul,one_mul]
    exact add_le_add hU hV

def packingCost (η : ℝ) := 1 + (1 / η) / log 2

theorem packingCost_pos (he : 0 < η) : 0 < packingCost η := by
  have : 0 < log 2 := log_pos (by norm_num)
  unfold packingCost
  positivity

theorem pack (hp : 1 ≤ P) (hb : 0 ≤ b) (he : 0 < η)
    (S : Finset τ) (hu : ∀ t ∈ S, h t ≤ P)
    (block : ∀ H : ℝ, 1 ≤ H → H ≤ P → ∀ U ⊆ S,
      (∀ t ∈ U, H ≤ h t ∧ h t < 2 * H) → (U.card : ℝ) ≤ b)
    (hl : ∀ t ∈ S, 1 ≤ h t) :
    (S.card : ℝ) ≤ packingCost η * P ^ η * b := by
  refine (pack_log hp hb S hu block le_rfl hp hl).trans ?_
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  apply mul_le_mul_of_nonneg_right _ hb
  rw [log_one,sub_zero,packingCost,add_mul,one_mul]
  apply add_le_add (one_le_rpow hp he.le)
  have ht := log_le_rpow_div (show 0 ≤ P by linarith) he
  exact (div_le_div_of_nonneg_right ht h₂.le).trans_eq (by ring)

end BeyondBox.BranchFactors
