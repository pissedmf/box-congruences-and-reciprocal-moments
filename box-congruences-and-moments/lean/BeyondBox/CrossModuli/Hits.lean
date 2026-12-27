module

public import BeyondBox.CrossModuli.Family

/-!
# Counting assignments hit at one or several indices
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossModuli

open scoped Topology


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cart (L : ℕ) (T : ι → ℝ) := Fintype.piFinset fun i => dyad L (T i)
def mass (r : ι → ℕ → ℕ) (x : ι → ℕ) := ∏ i, value (r i) (x i)

omit [DecidableEq ι] in
theorem mass_nonneg (r : ι → ℕ → ℕ) (x : ι → ℕ) : 0 ≤ mass r x :=
  prod_nonneg fun _ _ => value_nonneg ..

def boxMass (r : ι → ℕ → ℕ) (L : ℕ) (T : ι → ℝ) :=
  ∑ x ∈ cart L T, mass r x

theorem box_nonneg (r : ι → ℕ → ℕ) (L : ℕ) (T : ι → ℝ) : 0 ≤ boxMass r L T :=
  sum_nonneg fun _ _ => mass_nonneg ..

theorem box_eq (r : ι → ℕ → ℕ) (L : ℕ) (T : ι → ℝ) :
    boxMass r L T = ∏ i, total (r i) L (T i) :=
  (prod_univ_sum (fun i => dyad L (T i)) (fun i n => value (r i) n)).symm

variable {r : ι → ℕ → ℕ} {L p : ℕ} {T : ι → ℝ} (F : Family r L)

theorem Family.box_lower (ht : ∀ i, F.M ≤ T i) (hp : ∀ i, 0 < T i) :
    (∏ i, F.c i) * (∏ i, T i) ≤ boxMass r L T := by
  rw [← prod_mul_distrib,box_eq]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (F.pos i).le (hp i).le)
    (fun i _ => F.start i _ (ht i))

def penalty (r : ι → ℕ → ℕ) (p : ℕ) (s : Finset ι) (x : ι → ℕ) :=
  if ∀ i ∈ s, p ∣ x i then mass r x else 0

theorem penalty_nonneg (r : ι → ℕ → ℕ) (p : ℕ) (s : Finset ι) (x : ι → ℕ) :
    0 ≤ penalty r p s x := by unfold penalty; split <;> simp [mass_nonneg]

def cut (r : ι → ℕ → ℕ) (p : ℕ) (s : Finset ι) (i : ι) (n : ℕ) :=
  if i ∈ s then if p ∣ n then value (r i) n else 0 else value (r i) n

theorem penalty_product (p : ℕ) (s : Finset ι) (x : ι → ℕ) :
    penalty r p s x = ∏ i, cut r p s i (x i) := by
  rw [penalty]
  split
  · rename_i h
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s
    · simp [cut,hi,h i hi]
    · simp [cut,hi]
  · rename_i h
    push Not at h
    obtain ⟨i,hi,hd⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [cut,hi,hd])).symm

theorem Family.sum_penalty (ht : ∀ i, F.M ≤ T i) (hp : p.Prime) (hL : L < p)
    (s : Finset ι) :
    (∑ x ∈ cart L T, penalty r p s x) ≤ (F.R p)^s.card * boxMass r L T := by
  have hs : (F.R p)^s.card = ∏ i : ι, if i ∈ s then F.R p else 1 := by
    rw [prod_ite_mem,univ_inter,prod_const]
  simp_rw [penalty_product]
  rw [cart,← prod_univ_sum,hs,box_eq,← prod_mul_distrib]
  apply prod_le_prod₀
  · intro i _
    apply sum_nonneg
    intro n _
    unfold cut
    split_ifs <;> simp [value_nonneg]
  · intro i _
    by_cases hi : i ∈ s
    · simp only [cut,hi,↓reduceIte,← sum_filter]
      exact F.hit i _ (ht i) p hp hL
    · simp [cut,hi,total]

end BeyondBox.CrossModuli
