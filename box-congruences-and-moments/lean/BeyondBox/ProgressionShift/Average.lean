module

public import BeyondBox.ProgressionShift.Shift
public import BeyondBox.ProgressionShift.Ratio

/-!
# Averaging the short shifts, with the zero denominator isolated
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProgressionShift

variable {p : ℕ} [Fact p.Prime]

private theorem factor (χ : DirichletCharacter ℂ p) (U : ℕ) (t x : ZMod p) :
    ‖∑ u ∈ Icc 1 U, χ (x + (u : ZMod p) * t)‖ ≤
      summand χ U (t,x) + if t = 0 then (U : ℝ) else 0 := by
  by_cases ht : t = 0
  · subst t
    simp only [mul_zero, add_zero, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, norm_mul, Complex.norm_natCast, summand, ne_eq, not_true_eq_false, ite_false, ite_true, zero_add]
    exact mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)
  · have hf : ∀ u : ℕ, χ (x + u * t) = χ t * χ (x / t + u) := by
      intro u
      rw [← map_mul, mul_add, mul_div_cancel₀ _ ht, mul_comm t]
    simp only [hf, ← mul_sum, norm_mul, summand, ite_eq_left ht, ite_eq_right ht,
      add_zero, short]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

private theorem at_shift (χ : DirichletCharacter ℂ p) (U : ℕ)
    (A : Finset (ZMod p)) (t : ZMod p) (E : ℝ)
    (h : ∀ u : ℕ, u ≤ U → ‖∑ x ∈ A, χ x - ∑ x ∈ A, χ (x + u * t)‖ ≤ E) :
    (U : ℝ) * ‖∑ x ∈ A, χ x‖ ≤
      (∑ x ∈ A, summand χ U (t,x)) +
      (if t = 0 then (A.card : ℝ) * U else 0) + (U : ℝ) * E := by
  let y := ∑ x ∈ A, χ x
  let f := fun u : ℕ => ∑ x ∈ A, χ (x + u * t)
  have he : ‖∑ u ∈ Icc 1 U, (y - f u)‖ ≤ (U : ℝ) * E := by
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_sum (s := Icc 1 U) fun u hu => h u (mem_Icc.mp hu).2
  have hs : ‖∑ u ∈ Icc 1 U, f u‖ ≤
      (∑ x ∈ A, summand χ U (t,x)) + if t = 0 then (A.card : ℝ) * U else 0 := by
    unfold f
    rw [sum_comm]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => factor χ U t x)).trans ?_)
    by_cases ht : t = 0 <;> simp [ht, sum_add_distrib]
  have hv := (norm_sub_norm_le (∑ _u ∈ Icc 1 U, y) (∑ u ∈ Icc 1 U, f u))
  rw [sum_sub_distrib] at he
  have hb := hv.trans he
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, norm_mul, Complex.norm_natCast] at hb
  unfold y at hb
  linarith

theorem averaging (χ : DirichletCharacter ℂ p) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Widths ι) (a : (ι → ℤ) →+ ZMod p) (b : ZMod p)
    (hi : Set.InjOn (fun x => a x + b) h.grid) {U : ℕ} (hU : 0 < U) :
    let A := h.grid.image (fun x => a x + b)
    let B := (small h U).grid.image a
    (B.card : ℝ) * U * ‖∑ x ∈ A, χ x‖ ≤ shifted χ U A B +
      A.card * (U : ℝ) + (2:ℝ) * Fintype.card ι * ((B.card : ℝ) * A.card) := by
  intro A B
  let E := (2:ℝ) * Fintype.card ι * (A.card : ℝ) / U
  have hc := sum_le_sum (s := B) (fun t ht => at_shift χ U A t E
    (fun _ hu => shift χ h a b hi hU ht hu))
  have hz : (0 : ZMod p) ∈ B := by
    exact mem_image.mpr ⟨0, ((small h U).mem_grid _).mpr
      (fun i => ⟨le_rfl, by simpa using (small h U).pos i⟩), map_zero _⟩
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',ite_eq_left hz] at hc
  rw [shifted,sum_product,mul_assoc]
  have hu : (0:ℝ) < U := by positivity
  refine hc.trans ?_
  unfold E
  exact le_of_eq (by field_simp)

end BeyondBox.ProgressionShift
