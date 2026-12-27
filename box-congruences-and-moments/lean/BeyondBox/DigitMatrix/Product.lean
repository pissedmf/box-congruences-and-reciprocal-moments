module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Conditioning products on individual coordinates
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]

/-- Interchange a coordinate and an independent copy of it. -/
theorem exchange (q : ι → D → ℝ) (i : ι) (F : (ι → D) → D → ℝ) :
    (∑ x : ι → D, (∏ j, q j (x j)) * ∑ d, q i d * F x d) =
    ∑ x : ι → D, (∏ j, q j (x j)) * ∑ d, q i d * F (update x i d) (x i) := by
  let e : ((ι → D) × D) → (ι → D) × D := fun z => (update z.1 i z.2, z.1 i)
  have he : Involutive e := by
    rintro ⟨x, d⟩
    simp [e]
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (he.toPerm e) _ _ ?_
  rintro ⟨x, d⟩
  change _ = (∏ j, q j (update x i d j)) * (q i (x i) *
    F (update (update x i d) i (x i)) (update x i d i))
  rw [← mul_prod_erase univ (fun j => q j (x j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => q j (update x i d j)) (mem_univ i)]
  have hh : (∏ j ∈ univ.erase i, q j (update x i d j)) =
      ∏ j ∈ univ.erase i, q j (x j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [hh]
  simp only [update_idem, update_eq_self, update_self]
  ring

/-- Conditional expectation by replacing just one coordinate. -/
theorem resample (q : ι → D → ℝ) (i : ι) (h : ∑ d, q i d = 1)
    (f : (ι → D) → ℝ) :
    (∑ x : ι → D, (∏ j, q j (x j)) * f x) =
    ∑ x : ι → D, (∏ j, q j (x j)) * ∑ d, q i d * f (update x i d) := by
  simpa only [← sum_mul, h, one_mul] using exchange q i (fun x _ => f x)

/-- Multiply conditional bounds in any order given by the integer priorities.
Equal priorities are allowed if the factors are insensitive to each other. -/
theorem sum_product_le [Nonempty D] (t : ι → ℕ) (f : ι → (ι → D) → ℝ) (c : ι → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hc : ∀ i, 0 ≤ c i)
    (hpast : ∀ i j, j ≠ i → t j ≤ t i → ∀ x d, f j (update x i d) = f j x)
    (hstep : ∀ i x, (∑ d, f i (update x i d)) ≤ c i) :
    (∑ x : ι → D, ∏ i, f i x) ≤ ∏ i, c i := by
  let M : ℝ := Fintype.card D
  have hM : 0 < M := by unfold M; positivity
  have bound (s : Finset ι) :
      (∑ x : ι → D, ∏ j ∈ s, f j x) ≤ M ^ (Fintype.card ι - s.card) * ∏ j ∈ s, c j := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp [M]
      obtain ⟨i, hi, him⟩ := exists_max_image s t hs
      have hu (x : ι → D) (d : D) :
          (∏ j ∈ s, f j (update x i d)) = f i (update x i d) * ∏ j ∈ s.erase i, f j x := by
        rw [← mul_prod_erase s _ hi]
        congr 1
        exact prod_congr rfl fun j hj => hpast i j (mem_erase.mp hj).1
          (him j (mem_erase.mp hj).2) x d
      apply le_of_mul_le_mul_left _ hM
      calc
        _ = ∑ x : ι → D, ∑ d : D, ∏ j ∈ s, f j (update x i d) := by
          simpa [M, mul_sum] using exchange (fun _ : ι => fun _ : D => (1 : ℝ)) i
            (fun x _ => ∏ j ∈ s, f j x)
        _ ≤ ∑ x : ι → D, c i * ∏ j ∈ s.erase i, f j x := by
          apply sum_le_sum
          intro x _
          simp_rw [hu, ← sum_mul]
          exact mul_le_mul_of_nonneg_right (hstep i x) (prod_nonneg fun j _ => hf j x)
        _ ≤ c i * (M ^ (Fintype.card ι - (s.erase i).card) * ∏ j ∈ s.erase i, c j) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hi)) (hc i)
        _ = _ := by
          have he : Fintype.card ι - (s.erase i).card = Fintype.card ι - s.card + 1 := by
            rw [card_erase_of_mem hi]
            have := card_le_univ s
            have := card_pos.mpr hs
            omega
          rw [he, pow_succ, ← mul_prod_erase s c hi]
          ring
  simpa using bound univ

end BeyondBox.DigitMatrix
