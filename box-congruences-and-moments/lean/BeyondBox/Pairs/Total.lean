module

public import BeyondBox.Pairs.Slice

/-!
# Combining the sign gains with the count of frequency tuples
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

variable {H q : ℝ} {n : ℕ}

noncomputable def casesOf (n : ℕ) := (Fintype.card (Fin n → Signs) : ℝ)

theorem cases_pos (n : ℕ) : 0 < casesOf n := by
  unfold casesOf
  exact_mod_cast Fintype.card_pos

namespace Band

variable (B : Band n) {s : Finset Freq}

def charge (p : Fin n → Signs) :=
  ∏ j, exp (B.q*((dim (p j):ℝ)-1-16.15))

def cost := (5*B.H)^15 * exp (-16.15 * B.q * n)

theorem cancel (p : Fin n → Signs) :
    ((5*B.H)^15 * ∏ i, exp (-B.q*((dim (p i):ℝ)-1))) * B.charge p = B.cost := by
  rw [cost,charge,mul_assoc,← prod_mul_distrib]
  have he (x : ℝ) : exp (-B.q*(x-1))*exp (B.q*(x-1-16.15)) = exp (-16.15*B.q) := by
    rw [← exp_add]
    congr 1; ring
  simp only [he,prod_const,card_univ,Fintype.card_fin]
  rw [mul_comm _ (n:ℝ),exp_natCast_mul]

theorem one_piece (Y : Freq → ℝ) (p : Fin n → Signs)
    (hg : ∀ k ∈ s, B.good k) (he : ∀ k ∈ s, B.pattern k = p)
    (hY : ∀ k ∈ s, Y k ≤ B.charge (B.pattern k)) : ∑ k ∈ s, Y k ≤ B.cost := by
  have hc : 0 ≤ B.charge p := prod_nonneg fun _ _ => (exp_pos _).le
  calc
    _ ≤ ∑ _ ∈ s, B.charge p := sum_le_sum fun k hk => (he k hk) ▸ hY k hk
    _ = (s.card:ℝ) * B.charge p := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (B.piece p hg he) hc).trans_eq (B.cancel p)

theorem total (Y : Freq → ℝ) (hg : ∀ k ∈ s, B.good k)
    (hY : ∀ k ∈ s, Y k ≤ B.charge (B.pattern k)) :
    ∑ k ∈ s, Y k ≤ casesOf n * B.cost := by
  rw [← sum_fiberwise s B.pattern]
  apply le_trans (b := ∑ _ : Fin n → Signs, B.cost)
  · apply sum_le_sum
    intro p _
    exact B.one_piece _ p (fun k h => hg k (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2) (fun k h => hY k (mem_filter.mp h).1)
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact le_rfl

end Band

end BeyondBox.Pairs
