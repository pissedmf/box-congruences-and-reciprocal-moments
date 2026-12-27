module

public import BeyondBox.CommonFrequency.Orthogonality
public import BeyondBox.MultiplierMoment.Collision

/-!
# A square-root estimate for averaging over a subset of inverse multipliers
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open BeyondBox.MultiplierMoment

variable {T : ℕ} [NeZero T]

/-- The exact character-sum input. -/
def CharBound (q : ℕ) (D : ℝ) : Prop :=
  ∀ T : ℕ, T ∣ q → ∀ χ : DirichletCharacter ℂ T, χ ≠ 1 → ∀ X ≤ T,
    ‖∑ j ∈ segmentN X, χ j‖ ≤ D * Real.sqrt X

def coeff (f : ZMod T → ℝ) (χ : DirichletCharacter ℂ T) : ℂ :=
  ∑ t : ZMod T, conj (χ t) * (f t : ℂ)

def freq (A : Finset ℕ) (b : ℕ → ZMod T) (χ : DirichletCharacter ℂ T) : ℂ :=
  ∑ a ∈ A, χ (b a)

theorem mult_inverse (f : ZMod T → ℝ) (x : ZMod T) :
    ∑ χ : DirichletCharacter ℂ T, coeff f χ * χ x =
      (T.totient : ℂ) * (if IsUnit x then (f x : ℂ) else 0) := by
  unfold coeff
  simp only [sum_mul]
  rw [sum_comm]
  have h (t : ZMod T) (_ : t ∈ univ) :
      ∑ χ : DirichletCharacter ℂ T, conj (χ t) * ↑(f t) * χ x =
        (if IsUnit t ∧ t = x then (T.totient : ℂ) else 0) * f t := by
    rw [← ortho_conj,sum_mul]
    exact sum_congr rfl fun χ _ => by ring
  rw [sum_congr rfl h,sum_eq_single x]
  · simp only [and_true]
    split <;> simp
  · intro t _ ht
    simp [ht]
  · simp

theorem mult_expand (f : ZMod T → ℝ) (A : Finset ℕ) (b : ℕ → ZMod T) (X : ℕ) :
    (T.totient : ℂ) * (↑(∑ a ∈ A, ∑ j ∈ segmentN X,
      if IsUnit (b a * (j : ZMod T)) then f (b a * j) else 0) : ℂ) =
      ∑ χ : DirichletCharacter ℂ T,
        coeff f χ * freq A b χ * ∑ j ∈ segmentN X, χ j := by
  have h (χ : DirichletCharacter ℂ T) (_ : χ ∈ univ) :
      coeff f χ * freq A b χ * ∑ j ∈ segmentN X, χ j =
      ∑ a ∈ A, ∑ j ∈ segmentN X, coeff f χ * χ (b a * (j : ZMod T)) := by
    rw [freq,mul_sum (s := A),sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [map_mul,mul_assoc]
  push_cast
  rw [sum_congr rfl h,sum_comm (s := univ),mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := univ),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mult_inverse]
  split <;> simp

theorem coeff_sq {f : ZMod T → ℝ} {P W : ℝ} (hf : ∀ t, 0 ≤ f t) (hW : 0 ≤ W)
    (hc : ∀ t, IsUnit t → f t ≤ W) (hp : ∑ t, f t ≤ P) :
    ∑ χ : DirichletCharacter ℂ T, ‖coeff f χ‖^2 ≤ (T.totient : ℝ)*(W*P) := by
  unfold coeff
  rw [residue_squares (fun t => (f t : ℂ))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hW)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset IsUnit univ)
    (fun t _ _ => mul_nonneg hW (hf _)))
  refine sum_le_sum fun t ht => ?_
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (hc t (mem_filter.mp ht).2) (hf _)

theorem freq_sq (A : Finset ℕ) (b : ℕ → ZMod T) {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ t : ZMod T, IsUnit t → ((A.filter fun a => b a = t).card : ℝ) ≤ m) :
    ∑ χ : DirichletCharacter ℂ T, ‖freq A b χ‖^2 ≤ (T.totient : ℝ)*(m*A.card) := by
  have h := compressed_moment A b (fun _ => 1) (fun _ => 1)
    (by intros; norm_num) hm (by simpa using hf)
  simpa only [freq,mul_one,← map_sum,Complex.norm_conj,norm_one,one_pow,sum_const,
    nsmul_eq_mul,one_mul] using h

theorem coeff_one_le {f : ZMod T → ℝ} {P : ℝ} (hf : ∀ t, 0 ≤ f t) (hp : ∑ t, f t ≤ P) :
    ‖coeff f 1‖ ≤ P := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun t _ => ?_).trans hp)
  rw [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf t)]
  by_cases h : IsUnit t
  · rw [MulChar.one_apply h,norm_one,one_mul]
  rw [MulChar.map_nonunit _ h,norm_zero,zero_mul]
  exact hf _

end BeyondBox.CommonFrequency
