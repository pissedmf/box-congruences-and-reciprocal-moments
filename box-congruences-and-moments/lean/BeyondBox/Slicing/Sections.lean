module

public import BeyondBox.Grid.Avoid

/-!
# Counting the exceptional and ordinary slices together

The factor from the exceptional grid is paid only once, regardless
of the number of free coordinates, including when there are none.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.Slicing

variable {α τ F : Type*} [Fintype τ] [DecidableEq τ] [Field F]
  {n d : ℕ} {B D : ℝ}

theorem sections (u : τ → F) (hu : Function.Injective u) (Q : MvPolynomial (Fin n) F)
    (hq : Q ≠ 0) (E : Finset α) (s : α → Fin n → τ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hg : ∀ t, eval (u ∘ t) Q ≠ 0 → ((E.filter fun x => s x = t).card : ℝ) ≤ B)
    (hb : ∀ t, ((E.filter fun x => s x = t).card : ℝ) ≤ Fintype.card τ * D) :
    (E.card : ℝ) ≤ (Fintype.card τ : ℝ)^n * (B + Q.totalDegree * D) := by
  let bad (t : Fin n → τ) := eval (u ∘ t) Q = 0
  let T := univ.filter bad
  have hT := Grid.weighted (by norm_num) (Grid.mass_one hu) hq T
    (fun _ ht => (mem_filter.mp ht).2)
  rw [mul_one] at hT
  have hc : E.card = ∑ t, (E.filter fun x => s x = t).card :=
    card_eq_sum_card_fiberwise (f := s) (fun x _ => mem_univ _)
  rw [hc,Nat.cast_sum]
  let N := (Fintype.card τ : ℝ)
  calc
    _ ≤ ∑ t, (B + if bad t then N * D else 0) := by
      refine sum_le_sum fun t _ => ?_
      split_ifs with h
      · exact (hb t).trans (le_add_of_nonneg_left hB)
      simpa using hg t h
    _ = N^n * B + T.card * N * D := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fun,
        Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow]
      unfold T N
      ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hT hD).trans_eq (by ring))

end BeyondBox.Slicing
