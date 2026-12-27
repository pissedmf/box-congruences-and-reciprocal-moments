module

public import BeyondBox.CommonFrequency.Operator
public import BeyondBox.CommonFrequency.Lifts

/-!
# A multiplicative mixing bound with the principal character explicit
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open BeyondBox.MultiplierMoment

variable {T q : ℕ} [NeZero T] {D m P W : ℝ}

def packet (A : Finset ℕ) (b : ℕ → ZMod T) (f : ZMod T → ℝ) (j : ℕ) : ℝ :=
  ∑ a ∈ A, if IsUnit (b a * (j : ZMod T)) then f (b a * j) else 0

theorem mixed_cs (A : Finset ℕ) (b : ℕ → ZMod T) {f : ZMod T → ℝ}
    (hm : 0 ≤ m) (hW : 0 ≤ W)
    (hrow : ∀ t : ZMod T, IsUnit t → ((A.filter fun a => b a = t).card : ℝ) ≤ m)
    (hf : ∀ t, 0 ≤ f t) (hcap : ∀ t, IsUnit t → f t ≤ W) (hp : ∑ t, f t ≤ P) :
    ∑ χ : DirichletCharacter ℂ T, ‖coeff f χ‖ * ‖freq A b χ‖ ≤
      T.totient * Real.sqrt (W*P*(m*A.card)) := by
  have hp' := (sum_nonneg fun t _ => hf t).trans hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
  exact (mul_le_mul (coeff_sq hf hW hcap hp) (freq_sq A b hm hrow)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem principal_le (A : Finset ℕ) (b : ℕ → ZMod T) {f : ZMod T → ℝ}
    (hf : ∀ t, 0 ≤ f t) (hp : ∑ t, f t ≤ P) (X : ℕ) :
    ‖coeff f 1 * freq A b 1 * ∑ j ∈ segmentN X,
      (1 : DirichletCharacter ℂ T) (j : ZMod T)‖ ≤ P * A.card * X := by
  have h : ∀ (s : Finset ℕ) (g : ℕ → ZMod T),
      ‖∑ a ∈ s, (1 : DirichletCharacter ℂ T) (g a)‖ ≤ s.card := by
    intro s g
    refine (norm_sum_le _ _).trans ?_
    have h' (a : ℕ) (_ : a ∈ s) : ‖(1 : DirichletCharacter ℂ T) (g a)‖ ≤ 1 := by
      by_cases he : IsUnit (g a)
      · simp [MulChar.one_apply he]
      simp [MulChar.map_nonunit _ he]
    simpa using sum_le_sum h'
  have hp' := (sum_nonneg fun t _ => hf t).trans hp
  rw [norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul (coeff_one_le hf hp) (h A b) (norm_nonneg _) hp')
    (by simpa only [segment_card] using h (segmentN X) (fun j => j))
    (norm_nonneg _) (by positivity)

theorem mixing (hχ : CharBound q D) (hD : 0 ≤ D) (hT : T ∣ q)
    (A : Finset ℕ) (b : ℕ → ZMod T) {f : ZMod T → ℝ}
    (hm : 0 ≤ m) (hW : 0 ≤ W)
    (hrow : ∀ t : ZMod T, IsUnit t → ((A.filter fun a => b a = t).card : ℝ) ≤ m)
    (hf : ∀ t, 0 ≤ f t) (hcap : ∀ t, IsUnit t → f t ≤ W) (hp : ∑ t, f t ≤ P)
    {X : ℕ} (hX : X ≤ T) :
    ∑ j ∈ segmentN X, packet A b f j ≤
      P*A.card/T.totient*X + (D * Real.sqrt (W*P*(m*A.card))) * Real.sqrt X := by
  let F (χ : DirichletCharacter ℂ T) :=
    coeff f χ * freq A b χ * ∑ j ∈ segmentN X, χ j
  have hφ : (0:ℝ) < T.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos T)
  have h₁ : (T.totient : ℝ) * ∑ j ∈ segmentN X, packet A b f j ≤ ∑ χ, ‖F χ‖ := by
    simp only [packet]
    rw [sum_comm (s := segmentN X)]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_mul,Complex.ofReal_natCast,
      mult_expand]
    exact norm_sum_le _ _
  have h₂ : ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ T), ‖F χ‖ ≤
      T.totient * Real.sqrt (W*P*(m*A.card)) * (D * Real.sqrt X) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mixed_cs A b hm hW hrow hf hcap hp)
      (by positivity))
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset (1 : DirichletCharacter ℂ T) _)
      (fun _ _ _ => by positivity))
    refine sum_le_sum fun χ h => ?_
    unfold F
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hχ T hT χ (mem_erase.mp h).1 X hX)
      (by positivity)
  apply le_of_mul_le_mul_left _ hφ
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ T))] at h₁
  refine (h₁.trans (add_le_add h₂ (principal_le A b hf hp X))).trans_eq ?_
  field_simp
  ring

theorem inverse_multiplicity [NeZero q] (hT : T ∣ q) {A : Finset ℕ} (ha : Reduced q A)
    (t : ZMod T) :
    ((A.filter fun a : ℕ => (a : ZMod T)⁻¹ = t).card : ℝ) ≤ ((q/T : ℕ) : ℝ) := by
  have h := inverse_lift hT ha (fun x => if x = t then (1 : ℝ) else 0)
    (fun _ => by split <;> norm_num)
  rw [sum_ite_eq',ite_eq_left (mem_univ _),mul_one,sum_boole] at h
  exact h

end BeyondBox.CommonFrequency
