module

public import BeyondBox.UniformLittlewood.Base
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# C10. Factoring a bad denominator according to one varying prime
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

variable {S : Set ℕ} {p n H : ℕ} {Q x δ : ℝ}

theorem split_prime (hp : p ∈ S) :
    smoothPart S n = smoothPart (S \ {p}) n * p ^ n.factorization p := by
  let G := fun T : Set ℕ => n.primeFactors.filter (· ∈ T)
  let F := G S
  have he : G (S \ {p}) = F.erase p := by
    ext q
    simp only [F, G, mem_filter, Set.mem_sdiff, Set.mem_singleton_iff, mem_erase]
    tauto
  change (∏ q ∈ F, q ^ n.factorization q) =
    (∏ q ∈ G (S \ {p}), q ^ n.factorization q) * p ^ n.factorization p
  rw [he]
  by_cases h : p ∈ n.primeFactors
  · exact (prod_erase_mul _ _ (show p ∈ F from mem_filter.mpr ⟨h,hp⟩)).symm
  · have h₀ : n.factorization p = 0 := by
        by_contra hh
        apply h
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hh
    rw [h₀, pow_zero, mul_one, erase_eq_of_notMem (show p ∉ F by simp [F,G,h])]

theorem smoothPart_empty : smoothPart ∅ n = 1 := by simp [smoothPart]

/-- All possible contributions from `T` at a binary height. -/
theorem patterns (T : Finset ℕ) (H : ℕ) :
    ∃ V : Finset ℕ, V.card ≤ (H + 1)^T.card ∧
      ∀ n : ℕ, 0 < n → n ≤ 2^H → smoothPart T n ∈ V := by
  induction T using Finset.induction_on with
  | empty => exact ⟨{1},by simp,fun n _ _ => by simp [smoothPart_empty]⟩
  | @insert q T hq ih =>
    obtain ⟨V,hV,h⟩ := ih
    refine ⟨(V ×ˢ range (H+1)).image fun w => w.1 * q ^ w.2, ?_, ?_⟩
    · refine card_image_le.trans ?_
      rw [card_product, card_range, card_insert_of_notMem hq, pow_succ]
      exact Nat.mul_le_mul_right _ hV
    intro n hn hH
    have he : (↑(insert q T) : Set ℕ) \ {q} = T := by
      ext p
      simp only [Set.mem_sdiff, mem_coe, mem_insert, Set.mem_singleton_iff]
      by_cases h : p = q <;> simp [h, hq]
    rw [split_prime (p := q) (by simp), he]
    apply mem_image.mpr
    refine ⟨(smoothPart T n,n.factorization q),mem_product.mpr ⟨h n hn hH,mem_range.mpr ?_⟩,rfl⟩
    apply Nat.lt_succ_of_le
    by_cases h : q ∈ n.primeFactors
    · have hq' := (Nat.mem_primeFactors.mp h).1
      have hd := (hq'.pow_dvd_iff_le_factorization hn.ne').mpr
        (le_refl (n.factorization q))
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.pow_le_pow_left hq'.two_le _).trans ((Nat.le_of_dvd hn hd).trans hH))
    · have h₀ : n.factorization q = 0 := by
        by_contra hh
        apply h
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hh
      simp [h₀]

/-- Convert a small minimum into a forbidden interval. -/
theorem center_of_bad (hp : p ∈ S) (hn : 0 < n) (hQ : 0 < Q)
    (h : Q * weight S n * ‖((↑n * x - 0 : ℝ) : UnitAddCircle)‖ < δ) :
    ∃ (m i : ℕ) (a : ℤ), 0 < m ∧ n = smoothPart (S \ {p}) n * p^i * m ∧
      |x - (a : ℝ) / n| < δ / (Q * m) := by
  obtain ⟨m,hm⟩ := smoothPart_dvd (S := S) hn
  have hm' : 0 < m := Nat.pos_of_dvd_of_pos (by rw [hm]; exact dvd_mul_left _ _) hn
  refine ⟨m,n.factorization p,round ((n:ℝ)*x),hm',by rw [← split_prime hp]; exact hm,?_⟩
  rw [sub_zero, UnitAddCircle.norm_eq, weight] at h
  have h₀ : 0 < (smoothPart S n : ℝ) := by exact_mod_cast smoothPart_pos hn
  have h₁ : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₂ : (n:ℝ) = smoothPart S n * (m:ℝ) := by exact_mod_cast hm
  conv => lhs; arg 1; lhs; rw [← mul_div_cancel_left₀ x h₁.ne']
  rw [← sub_div, abs_div, abs_of_pos h₁, div_lt_div_iff₀ h₁
    (by positivity)]
  field_simp at h
  conv => rhs; rw [h₂]
  nlinarith [mul_lt_mul_of_pos_right h (show 0 < (m:ℝ) by positivity)]

end BeyondBox.UniformLittlewood
