module

public import BeyondBox.Targets.Weights

/-!
# Orthogonality with a common additive frequency
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

theorem sum_range {M : Type*} [AddCommMonoid M] (f : ZMod q → M) :
    ∑ x : ZMod q, f x = ∑ i ∈ range q, f i := by
  refine sum_bij' (fun x _ => x.val) (fun i _ => ↑i)
    (fun x _ => mem_range.mpr x.val_lt) (fun _ _ => mem_univ _)
    (fun x _ => ZMod.natCast_zmod_val x)
    (fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi)) ?_
  intro x _
  rw [ZMod.natCast_zmod_val]

theorem sum_nonzero {M : Type*} [AddCommMonoid M] (f : ZMod q → M) :
    ∑ x ∈ univ.erase (0 : ZMod q), f x = ∑ i ∈ Ico 1 q, f i := by
  refine sum_bij' (fun x _ => x.val) (fun i _ => ↑i) ?_ ?_
    (fun x _ => ZMod.natCast_zmod_val x)
    (fun i hi => ZMod.val_natCast_of_lt (mem_Ico.mp hi).2) ?_
  · intro x hx
    exact mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr (fun h =>
      (mem_erase.mp hx).1 (by rw [← ZMod.natCast_zmod_val x,h,Nat.cast_zero])),x.val_lt⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    exact mem_erase.mpr ⟨fun e => by
      have := congrArg ZMod.val e
      rw [ZMod.val_zero] at this
      rw [ZMod.val_natCast_of_lt h₂] at this
      omega,mem_univ _⟩
  · intro x _
    rw [ZMod.natCast_zmod_val]

theorem orthogonal (x : ZMod q) :
    ∑ y : ZMod q, char (x * y) = if x = 0 then (q : ℂ) else 0 := by
  rw [sum_range]
  exact ortho x

theorem conj_char (x : ZMod q) : conj (char x) = char (-x) := by
  rw [← Complex.inv_eq_conj (unit x)]
  exact (AddChar.map_neg_eq_inv ZMod.stdAddChar x).symm

variable {α : Type*}

theorem square_sum (s : Finset α) (b : α → ℂ) :
    ‖∑ i ∈ s, b i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (b i * conj (b j)).re := by
  rw [Complex.sq_norm,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,
    map_sum,sum_mul]
  simp only [mul_sum,Complex.re_sum]

/-- Average over the common additive frequency before taking absolute values.
This version keeps the signs of the off-diagonal terms. -/
theorem common_frequency (s : Finset α) (b : α → ℂ) (p : α → ZMod q) :
    ∑ y : ZMod q, ‖∑ i ∈ s, b i * char (p i * y)‖ ^ 2 =
    (q : ℝ) * ∑ i ∈ s, ∑ j ∈ s, if p i = p j then (b i * conj (b j)).re else 0 := by
  simp only [square_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h (y : ZMod q) : b i * char (p i * y) * conj (b j * char (p j * y)) =
      b i * conj (b j) * char ((p i - p j) * y) := by
    rw [map_mul,conj_char,sub_mul,sub_eq_add_neg,addition]
    ring
  simp only [h,← Complex.re_sum,← mul_sum,orthogonal,sub_eq_zero]
  split <;> simp [Complex.mul_re,mul_comm]

theorem diagonal (s : Finset (ZMod q)) (b : ZMod q → ℂ) :
    ∑ y : ZMod q, ‖∑ k ∈ s, b k * char (k * y)‖ ^ 2 =
      (q : ℝ) * ∑ k ∈ s, ‖b k‖ ^ 2 := by
  rw [common_frequency s b (fun x => x)]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  simp [hk,Complex.sq_norm,Complex.normSq_apply]

end BeyondBox.CommonFrequency
