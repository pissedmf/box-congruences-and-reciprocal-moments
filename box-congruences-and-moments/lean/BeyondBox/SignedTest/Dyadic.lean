module

public import BeyondBox.SignedTest.Rect

/-!
# Scaled minimum and dyadic sum from the distribution of short vectors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


private theorem tail_dyadic {ι : Type} (S : Finset ι) (t : ι → ℝ) {A B T : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hT : 0 < T) (ht : ∀ i ∈ S, T / 2^k ≤ t i)
    (h : ∀ u : ℝ, 0 < u → u ≤ T →
      ((S.filter fun i => t i ≤ u).card:ℝ) ≤ A*u^2 + B*u) :
    ∑ i ∈ S, max (1/t i - 1/T) 0 ≤ 4*A*T + 2*k*B := by
  induction k generalizing T with
  | zero =>
    have hz : ∑ i ∈ S, max (1/t i - 1/T) 0 = 0 := by
      refine sum_eq_zero fun i hi => max_eq_right (sub_nonpos.mpr ?_)
      exact one_div_le_one_div_of_le hT (by simpa using ht i hi)
    rw [hz,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    positivity
  | succ k ih =>
    have hh : 0 < T/2 := by positivity
    have hh' : T/2 ≤ T := by linarith
    have hl (i) (hi : i ∈ S) : T/2 / 2^k ≤ t i := by
      rw [show T/2 / 2^k = T / 2^(k+1) by rw [pow_succ]; field_simp]
      exact ht i hi
    have hr := ih hh hl fun u hu hu' => h u hu (hu'.trans hh')
    have hs : (∑ i ∈ S, (if t i ≤ T then 2/T else 0)) ≤ 2*A*T + 2*B := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (h T hT le_rfl)
        (show 0 ≤ 2/T by positivity)).trans_eq (by field_simp)
    calc
      _ ≤ ∑ i ∈ S, ((if t i ≤ T then 2/T else 0) + max (1/t i - 1/(T/2)) 0) := by
        apply sum_le_sum
        intro i _
        split_ifs with hi
        · have he : 1/(T/2) = 2/T := by field_simp
          rw [he]
          have hm := le_max_left (1/t i - 2/T) 0
          have hn := le_max_right (1/t i - 2/T) 0
          exact max_le (by linarith [one_div_pos.mpr hT]) (add_nonneg (by positivity) hn)
        · have hm := one_div_le_one_div_of_le hT (le_of_not_ge hi)
          exact max_le (by linarith [le_max_right (1/t i - 1/(T/2)) (0:ℝ)])
            (by simp)
      _ ≤ _ := by rw [sum_add_distrib,Nat.cast_succ]; linarith

/-- Starting at the optimizing scale, a quadratic counting term costs no
logarithm. The linear counting term costs one logarithm. -/
theorem dyadic {ι : Type} (S : Finset ι) (t : ι → ℝ) {A B T : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hT : 0 < T) (ht : ∀ i ∈ S, T / 2^k ≤ t i)
    (h : ∀ u : ℝ, 0 < u → u ≤ T →
      ((S.filter fun i => t i ≤ u).card:ℝ) ≤ A*u^2 + B*u) :
    ∑ i ∈ S, 1 / t i ≤ S.card/T + 4*A*T + 2*k*B := by
  have hm := sum_le_sum (s := S) (fun i _ => le_max_left (1/t i - 1/T) (0:ℝ))
  have hr := hm.trans (tail_dyadic S t hA hT ht h)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one_div] at hr
  linarith

open Plane

/-- A shortest vector is attained in any nontrivial kernel. -/
theorem shortest {G : Type} [AddCommGroup G] (φ : (ℤ × ℤ) →+ G)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (hn : ∃ p, φ p = 0 ∧ p ≠ 0) :
    ∃ t : ℝ, 0 < t ∧
      (∀ p : ℤ × ℤ, φ p = 0 → |(p.1:ℝ)| < t * U → |(p.2:ℝ)| < t * V → p = 0) ∧
      ∃ p : ℤ × ℤ, φ p = 0 ∧ p ≠ 0 ∧ |(p.1:ℝ)| ≤ t * U ∧ |(p.2:ℝ)| ≤ t * V := by
  let f := fun p : ℤ × ℤ => max (|(p.1:ℝ)| / U) (|(p.2:ℝ)| / V)
  have hmem (t : ℝ) (p : ℤ × ℤ) : p ∈ box U V t ↔ f p ≤ t := by
    rw [mem_box]
    exact and_congr (div_le_iff₀ hU).symm (div_le_iff₀ hV).symm |>.trans max_le_iff.symm
  obtain ⟨p,hp,hp'⟩ := hn
  let S := (box U V (f p)).filter fun q => φ q = 0 ∧ q ≠ 0
  have hin : p ∈ S := mem_filter.mpr ⟨(hmem _ _).mpr le_rfl,hp,hp'⟩
  obtain ⟨q,hq,hm⟩ := exists_min_image S f ⟨p,hin⟩
  obtain ⟨hb,hq,hq'⟩ := mem_filter.mp hq
  have hqf := mem_box.mp ((hmem (f q) q).mpr le_rfl)
  have hpos : 0 < f q := by
    by_contra! h
    have he₁ := abs_nonpos_iff.mp (hqf.1.trans (mul_nonpos_of_nonpos_of_nonneg h hU.le))
    have he₂ := abs_nonpos_iff.mp (hqf.2.trans (mul_nonpos_of_nonpos_of_nonneg h hV.le))
    exact hq' (Prod.ext (Int.cast_eq_zero.mp he₁) (Int.cast_eq_zero.mp he₂))
  refine ⟨f q,hpos,?_,q,hq,hq',hqf⟩
  intro x hx h₁ h₂
  have ht : f x < f q := max_lt ((div_lt_iff₀ hU).mpr h₁) ((div_lt_iff₀ hV).mpr h₂)
  by_contra hx'
  exact ht.not_ge (hm x (mem_filter.mpr
    ⟨(hmem _ _).mpr (ht.le.trans ((hmem _ _).mp hb)),hx,hx'⟩))

end BeyondBox.SignedTest
