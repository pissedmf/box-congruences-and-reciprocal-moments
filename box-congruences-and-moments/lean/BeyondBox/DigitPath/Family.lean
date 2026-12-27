module

public import BeyondBox.DigitPath.Return
public import BeyondBox.DigitPath.Gauss
public import BeyondBox.DigitPath.Evaluate
public import BeyondBox.DigitPath.Almost
public import BeyondBox.DigitPath.Risk

/-!
# A large exceptional-set complement with a deterministic member
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


open BeyondBox.ApproxPath BeyondBox.CommonFrequency
open MeasureTheory

def family32 (bad : Bad) : Set ℝ :=
  {α | ∃ f, law32.Valid f ∧ {q | Hit f (test32 bad q)}.Finite ∧ value f = α}

def selected32 (bad : Bad) : ℕ → ℕ := law32.select (test32 bad) trunc32

theorem family32_dimension (bad : Bad) :
    ENNReal.ofReal exponent32 ≤ dimH (family32 bad) :=
  (tail32 bad).dimension density32 exponent32_pos exponent32_upper (by norm_num)
    (fun f h hf => ⟨f,h,hf,rfl⟩)

theorem selected32_mem (bad : Bad) : value (selected32 bad) ∈ family32 bad :=
  ⟨selected32 bad,law32.select_valid _ _,(tail32 bad).finite,rfl⟩

theorem selected32_precision (bad : Bad) (m : ℕ) :
    |value (selected32 bad) - (rat (selected32 bad) (m+1):ℝ)| ≤ (1/2:ℝ)^m :=
  (law32.select_valid (test32 bad) trunc32).precision m

/-- Membership includes a bounded-digit presentation and a uniform Diophantine constant. -/
def Bounded32 (α : ℝ) : Prop :=
  Irrational α ∧ α ∈ Set.Ioo 0 1 ∧ (∀ n, 1 ≤ gaussDigit α n ∧ gaussDigit α n ≤ 32) ∧
    ∀ d : ℕ, 0 < d → ∀ b : ℤ, 1 ≤ 132*d*|(d:ℝ)*α-b|

theorem family32_bounded {bad : Bad} {α : ℝ} (h : α ∈ family32 bad) : Bounded32 α := by
  obtain ⟨f,hf,_,rfl⟩ := h
  refine ⟨hf.irrational,hf.value_mem,?_,fun _ hd b => badly_approximable hf hd b⟩
  intro n
  rw [hf.digit_eq]
  exact mem_Icc.mp (hf n)

theorem family32_approx {bad : Bad} {α : ℝ} (d : DigitTest bad) (h : α ∈ family32 bad)
    {s : ℝ} (hs : 0 < s) : ApproxTest α 1.1 0.01 0.002 s := by
  obtain ⟨f,hf,hu,rfl⟩ := h
  exact approx32 d hf hu hs

end BeyondBox.DigitPath
