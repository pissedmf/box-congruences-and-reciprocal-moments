module

public import BeyondBox.SiftTuples.Main
public import BeyondBox.MarkedComparison.Lists
public import BeyondBox.LocalTitchmarsh.Savings

/-!
# Counting dyadic slots in a reserve interval
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

open BeyondBox.MarkedComparison BeyondBox.LocalTitchmarsh

variable {ι : Type*}

theorem band_log_range {L a b : ℝ} (hL : 0 < L) (j : ℕ) :
    (L ^ a ≤ (2:ℝ)^j ∧ (2:ℝ)^(j+1) ≤ L ^ b) ↔
    (a * log L / log 2 ≤ j ∧ ((j+1:ℕ):ℝ) ≤ b * log L / log 2) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  rw [← Real.log_le_log_iff (by positivity : 0 < L^a) (by positivity),
    ← Real.log_le_log_iff (by positivity : 0 < (2:ℝ)^(j+1)) (by positivity),
    Real.log_rpow hL, Real.log_rpow hL, Real.log_pow, Real.log_pow,
    div_le_iff₀ h₂, le_div_iff₀ h₂]

theorem slot_card (D : Layout ι) {s : Slot ι} {L a b : ℝ}
    (hL : 0 < L) (hl : D.lower s = L^a) (hu : D.upper s = L^b)
    (hcap : D.upper s ≤ (2:ℝ)^D.cap)
    (h₀ : 3 ≤ a * log L / log 2)
    (h₁ : a * log L / log 2 + 1 ≤ b * log L / log 2) :
    (D.indices s).card = (bandIndices (a * log L / log 2)
      (b * log L / log 2) s.2.2).card := by
  symm
  refine card_bij (fun n _ => 4*n + s.2.2.val) ?_ ?_ ?_
  · intro n hn
    rw [D.exact_indices hcap,hl,hu,band_log_range hL]
    exact ⟨by omega,(bandIndex_mem h₀ h₁ _ _).mp hn⟩
  · intro n _ m _ he
    omega
  · intro j hj
    rw [D.exact_indices hcap,hl,hu,band_log_range hL] at hj
    have he : 4*(j/4) + s.2.2.val = j := by omega
    exact ⟨j/4,(bandIndex_mem h₀ h₁ _ _).mpr (by rw [he]; exact hj.2),he⟩

theorem reserve_cards (D : Layout ι) (i : ι) {L a η : ℝ}
    (hL : 1 ≤ L) (ha : 8*η ≤ a)
    (hs : 5 * log 2 ≤ η * log L)
    (hl : D.mid i = L^(a - 2*η)) (hu : D.top i = L^(a-η))
    (hcap : D.top i ≤ (2:ℝ)^D.cap) :
    |((∑ r : Fin 4, (D.indices (true,i,r)).card : ℕ):ℝ) * log 2 - η * log L| ≤
      5 * log 2 := by
  let lo := (a - 2*η) * log L / log 2
  let hi := (a - η) * log L / log 2
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hl₀ : 3 ≤ lo := by
    unfold lo
    rw [le_div_iff₀ h₂]
    linarith [mul_le_mul_of_nonneg_right ha (log_nonneg hL)]
  have hu₀ : lo + 1 ≤ hi := by
    unfold lo hi
    rw [le_div_iff₀ h₂,add_mul,div_mul_cancel₀ _ h₂.ne']
    linarith
  have hdiff : (hi-lo)*log 2 = η * log L := by
    unfold hi lo
    rw [sub_mul,div_mul_cancel₀ _ h₂.ne',div_mul_cancel₀ _ h₂.ne']
    ring
  let f (r : Fin 4) := ((D.indices (true,i,r)).card : ℝ) * log 2 - η * log L/4
  have h (r : Fin 4) : |f r| ≤ 5 * log 2 / 4 := by
    have he := slot_card D (s := (true,i,r)) (zero_lt_one.trans_le hL)
      (a := a-2*η) (b := a-η) (by simpa [Layout.lower] using hl)
      (by simpa [Layout.upper] using hu) (by simpa [Layout.upper] using hcap) hl₀ hu₀
    have hc := bandIndex_card hl₀ hu₀ r
    rw [abs_le] at hc
    unfold f
    rw [he,abs_le]
    change - (5 * log 2 / 4) ≤ (↑(bandIndices lo hi r).card:ℝ) * log 2 - η * log L / 4 ∧ _
    constructor <;> linarith [mul_le_mul_of_nonneg_right hc.1 h₂.le,
      mul_le_mul_of_nonneg_right hc.2 h₂.le]
  have hx := (abs_sum_le_sum_abs f univ).trans (sum_le_sum fun r _ => h r)
  unfold f at hx
  rw [sum_sub_distrib,← sum_mul,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at hx
  rw [Nat.cast_sum]
  push_cast at hx
  rw [show 4 * (η * log L / 4) = η * log L by ring,
    show 4 * (5 * log 2 / 4) = 5 * log 2 by ring] at hx
  exact hx

end BeyondBox.TupleBudgets
