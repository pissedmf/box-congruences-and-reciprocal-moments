module

public import BeyondBox.StructuredEnergy.Ratio
public import BeyondBox.StructuredEnergy.Line
public import Mathlib.Analysis.Real.Sqrt

/-!
# Line costs, including the two axis directions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {K : Type*} [Field K] [DecidableEq K] {A B : Finset K} {n : ℕ} {M : ℝ}

/-- Slope none denotes the vertical direction. -/
def hits (ℓ : Option K × K) (w : K × K) : Prop :=
  match ℓ.1 with
  | none => w.1 = ℓ.2
  | some a => w.2 = a * w.1 + ℓ.2

def weight (A B : Finset K) (n : ℕ) (a : Option K) : ℝ :=
  if a ∈ ({none, some 0} : Finset (Option K)) then n else
    (ratioSet (diff A) (diff B) (a.getD 0)).card

theorem weight_card (ha : A.card ≤ n) (hb : B.card ≤ n) (ℓ : Option K × K) :
    (((A ×ˢ B).filter (hits ℓ)).card : ℝ) ≤ 1 + weight A B n ℓ.1 := by
  rcases ℓ with ⟨_|a,b⟩
  · suffices ((A ×ˢ B).filter (hits (none,b))).card ≤ n by
      simp only [weight, mem_insert, true_or, ↓reduceIte]
      exact (Nat.cast_le.mpr this).trans (le_add_of_nonneg_left zero_le_one)
    apply le_trans _ hb
    exact card_le_card_of_injOn Prod.snd
      (fun _ hx => (mem_product.mp (mem_filter.mp hx).1).2)
      fun _ hx _ hy he => Prod.ext
        ((show _ = b from (mem_filter.mp hx).2).trans (show _ = b from (mem_filter.mp hy).2).symm) he
  · by_cases hz : a = 0
    · subst a
      have hx : ∀ w ∈ (A ×ˢ B).filter (hits (some 0,b)), w.2 = b := by
        intro w hw
        simpa [hits] using (mem_filter.mp hw).2
      have h : ((A ×ˢ B).filter (hits (some 0,b))).card ≤ n := by
        apply le_trans _ ha
        exact card_le_card_of_injOn Prod.fst
          (fun _ hw => (mem_product.mp (mem_filter.mp hw).1).1)
          fun _ h₁ _ h₂ he => Prod.ext he ((hx _ h₁).trans (hx _ h₂).symm)
      simp only [weight, mem_insert, mem_singleton, or_true, ↓reduceIte]
      exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_left zero_le_one)
    · have h : ((A ×ˢ B).filter (onLine (a,b))).card ≤
          1 + (ratioSet (diff A) (diff B) a).card :=
        extra_line (ℓ := (a,b)) (P := A ×ˢ B) Subset.rfl hz
          (fun _ hw he => mem_filter.mpr ⟨hw,he⟩)
      have he : (A ×ˢ B).filter (hits (some a,b)) = (A ×ˢ B).filter (onLine (a,b)) := by
        ext w
        simp [hits,onLine]
      rw [he]
      simpa [weight,hz] using (Nat.cast_le (α := ℝ)).mpr h

theorem weight_sq (T : Finset (Option K)) (n : ℕ)
    (h₁ : ((diff A).mulEnergy (diff A) : ℝ) ≤ M)
    (h₂ : ((diff B).mulEnergy (diff B) : ℝ) ≤ M) :
    ∑ a ∈ T, (weight A B n a)^2 ≤ 2 * (n:ℝ)^2 + M := by
  let Z : Finset (Option K) := {none, some 0}
  rw [← sum_filter_add_sum_filter_not T (fun a => a ∈ Z)]
  apply add_le_add
  · calc
      _ = ∑ _ ∈ T.filter (· ∈ Z), (n:ℝ)^2 := by
        exact sum_congr rfl fun _ ha => by rw [weight, ite_eq_left (mem_filter.mp ha).2]
      _ ≤ ∑ _ ∈ Z, (n:ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg (fun _ ha => (mem_filter.mp ha).2)
          (fun _ _ _ => sq_nonneg _)
      _ = _ := by simp [Z]
  · let f := fun a : Option K => a.getD 0
    let U := T.filter (· ∉ Z)
    have hi : Set.InjOn f (↑U : Set (Option K)) := by
      rintro (_|a) ha (_|b) hb he <;> simp_all [f,U,Z]
    have h := ratio_mean (U.image f) (by simp [diff]) (by simp [diff]) h₁ h₂
    rw [sum_image hi] at h
    exact le_trans (le_of_eq (sum_congr rfl fun _ ha => by
      rw [weight, ite_eq_right (mem_filter.mp ha).2])) h

end BeyondBox.StructuredEnergy
