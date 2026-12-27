module

public import BeyondBox.DigitPath.Growth

/-!
# Identification with the simple continued-fraction digits from the Gauss map
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


def Law.shift (A : Law) : Law where
  B n := A.B (n+1)
  Bpos n := A.Bpos (n+1)
  w n := A.w (n+1)
  pos n := A.pos (n+1)
  total n := A.total (n+1)

def tail (f : ℕ → ℕ) (n : ℕ) := f (n+1)

def gauss (x : ℝ) : ℝ := x⁻¹ - ⌊x⁻¹⌋₊

/-- The digit with index 0 is the first digit after the integer part. -/
def gaussDigit (x : ℝ) (n : ℕ) : ℕ := ⌊((gauss^[n]) x)⁻¹⌋₊

namespace Law.Valid

variable {A : Law} {f : ℕ → ℕ} {x : ℝ}

theorem tail_valid (h : A.Valid f) : A.shift.Valid (tail f) :=
  fun n => h (n+1)

theorem value_mem (h : A.Valid f) : value f ∈ Set.Ioo 0 1 := by
  obtain ⟨y,hy,he⟩ := h.inside 0
  have hv : y = value f := by simpa [cf,start,chart] using he
  rw [hv] at hy
  have hn : value f ≠ 0 := by simpa using h.irrational.ne_rat 0
  have ho : value f ≠ 1 := by simpa using h.irrational.ne_rat 1
  exact ⟨lt_of_le_of_ne hy.1 (Ne.symm hn),lt_of_le_of_ne hy.2 ho⟩

theorem unique (h : A.Valid f) (hx : ∀ n : ℕ, x ∈ closedCell (cf f (n+1))) :
    value f = x := by
  by_contra he
  have hp : 0 < |value f-x| := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/|value f-x|)
  have hq : (n:ℝ) ≤ (cf f (n+1)).den := by
    rw [← h.den]
    exact_mod_cast (Nat.le_succ n).trans (h.den_lower (n+1))
  have hm := (cf_sound h (n+1)).distance (h.inside _) (hx _)
  have hu : (1:ℝ) ≤ (cf f (n+1)).den := by exact_mod_cast (cf_sound h (n+1)).pos
  have hv : 1 < (cf f (n+1)).den * |value f-x| := (div_lt_iff₀ hp).mp (hn.trans_le hq)
  have hh := (le_div_iff₀ (by positivity : 0 < ((cf f (n+1)).den:ℝ)^2)).mp hm
  have hl : ((cf f (n+1)).den:ℝ) ≤ ((cf f (n+1)).den:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hl hp.le]

theorem shifted_chart (h : A.Valid f) (n : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    chart (cf f (n+1)) x = 1 / ((f 0:ℝ) + chart (cf (tail f) n) x) := by
  induction n generalizing x with
  | zero =>
    change chart ((cf f 0).advance (f 0)) x = _
    rw [chart_substitution (cf_sound h 0) (mem_Icc.mp (h 0)).1 hx.1]
    simp [cf,start,chart]
  | succ n ih =>
    have hj := (mem_Icc.mp (h (n+1))).1
    have hp : 1 ≤ (f (n+1):ℝ)+x := by
      exact le_add_of_le_of_nonneg (by exact_mod_cast hj) hx.1
    rw [cf,chart_substitution (cf_sound h (n+1)) hj hx.1]
    change _ = 1 / ((f 0:ℝ) + chart ((cf (tail f) n).advance (f (n+1))) x)
    rw [chart_substitution (cf_sound h.tail_valid n) hj hx.1]
    apply ih
    have hu : 0 < (f (n+1):ℝ)+x := by linarith
    exact ⟨(one_div_pos.mpr hu).le,(div_le_iff₀ hu).mpr (by linarith)⟩

theorem reciprocal (h : A.Valid f) :
    (value f)⁻¹ = (f 0:ℝ) + value (tail f) := by
  have he : value f = 1 / ((f 0:ℝ) + value (tail f)) := by
    apply h.unique
    intro n
    obtain ⟨x,hx,he⟩ := h.tail_valid.inside n
    exact ⟨x,hx,by rw [h.shifted_chart n hx,he]⟩
  rw [he,one_div,inv_inv]

theorem floor_inv (h : A.Valid f) : ⌊(value f)⁻¹⌋₊ = f 0 := by
  have h₁ := h.tail_valid.value_mem
  rw [Nat.floor_eq_iff (inv_nonneg.mpr h.value_mem.1.le),h.reciprocal]
  exact ⟨le_add_of_nonneg_right h₁.1.le,add_lt_add_right h₁.2 _⟩

theorem gauss_eq (h : A.Valid f) : gauss (value f) = value (tail f) := by
  rw [gauss,h.floor_inv,h.reciprocal,add_sub_cancel_left]

theorem digit_eq (h : A.Valid f) (n : ℕ) : gaussDigit (value f) n = f n := by
  induction n generalizing f A with
  | zero => exact h.floor_inv
  | succ n ih =>
    rw [gaussDigit,Function.iterate_succ_apply,h.gauss_eq]
    exact ih h.tail_valid

end Law.Valid

end BeyondBox.DigitPath
