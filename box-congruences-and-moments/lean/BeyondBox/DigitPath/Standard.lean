module

public import BeyondBox.DigitPath.Family
public import Mathlib.Algebra.ContinuedFractions.Computation.Translations

/-!
# Agreement with Mathlib continued fractions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DigitPath


namespace Law.Valid

variable {A : Law} {f : ℕ → ℕ}

theorem integer_part (h : A.Valid f) : ⌊value f⌋ = 0 := by
  rw [Int.floor_eq_iff,Int.cast_zero,zero_add]
  exact ⟨h.value_mem.1.le,h.value_mem.2⟩

theorem inverse_integer (h : A.Valid f) : ⌊(value f)⁻¹⌋ = (f 0:ℤ) := by
  rw [Int.floor_eq_iff,Int.cast_natCast,h.reciprocal]
  exact ⟨le_add_of_nonneg_right h.tail_valid.value_mem.1.le,
    add_lt_add_right h.tail_valid.value_mem.2 _⟩

theorem inverse_fract (h : A.Valid f) : Int.fract (value f)⁻¹ = value (tail f) := by
  rw [Int.fract,h.inverse_integer,Int.cast_natCast,h.reciprocal,add_sub_cancel_left]

private theorem coefficients_aux (h : A.Valid f) {x : ℝ} (hx : Int.fract x = value f)
    (n : ℕ) : (GenContFract.of x).s.get? n = some ⟨1,(f n:ℝ)⟩ := by
  induction n generalizing f A x with
  | zero =>
    have hp : Int.fract x ≠ 0 := hx.symm ▸ h.value_mem.1.ne'
    change (GenContFract.of x).s.head = _
    rw [GenContFract.of_s_head hp,hx,h.inverse_integer,Int.cast_natCast]
  | succ n ih =>
    rw [GenContFract.of_s_succ,hx]
    exact ih h.tail_valid h.inverse_fract

/-- The partial numerators are all one. The partial denominators are precisely the digits. -/
theorem coefficients (h : A.Valid f) (n : ℕ) :
    (GenContFract.of (value f)).s.get? n = some ⟨1,(f n:ℝ)⟩ :=
  coefficients_aux h (by rw [Int.fract,h.integer_part,Int.cast_zero,sub_zero]) n

end Law.Valid

/-- The positive entries of the usual simple continued fraction stay in the alphabet. -/
def Standard32 (α : ℝ) : Prop :=
  (GenContFract.of α).h = 0 ∧
    ∀ n, ∃ j ∈ Icc 1 (32:ℕ), (GenContFract.of α).s.get? n = some ⟨1,(j:ℝ)⟩

theorem family32_standard {bad : Bad} {α : ℝ} (h : α ∈ family32 bad) : Standard32 α := by
  obtain ⟨f,hf,_,rfl⟩ := h
  refine ⟨?_,fun n => ⟨f n,hf n,hf.coefficients n⟩⟩
  rw [GenContFract.of_h_eq_floor,hf.integer_part,Int.cast_zero]

end BeyondBox.DigitPath
