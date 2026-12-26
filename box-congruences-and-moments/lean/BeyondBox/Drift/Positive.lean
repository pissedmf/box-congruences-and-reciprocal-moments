module

public import BeyondBox.Drift.Parameters

/-!
# The near-denominator estimate for positive drift
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Endpoint Hyperbola
open Size hiding row
open scoped Topology

namespace Drift

variable {a h k : ℤ} {q d i j m n u v J : ℕ}
  {A B C L T X Y Z t z x y : ℝ}

variable {p w : ℕ × ℕ}

variable {α s c δ ρ ε N : ℝ} {P : ℕ → Prop} {r : ℚ}

open Limit

variable (hu : Supply Z) (hr : Range Z C q)
    (hA : 0 < A) (hB : 0 < B) (h₁ : A ≤ C) (h₂ : B ≤ C)
    (hc : 0 < c) (hρ : 0 < ρ) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (hZ : C+2*c ≤ Z) (hZ' : 2*C/δ < Z)
include hu hr hA hB h₁ h₂ hc hρ hδ hd hZ hZ'

theorem positive (ha : IsCoprime a (q:ℤ)) (hP : ArcTest α s (c/Z^200) P)
    (he : T = ((q:ℝ)*α-a)*(A*Z^200)*(B*Z^200)) (ht : 0 < T) (hT : T ≤ C*Z)
    (hs : 2*c*(g q)^3 ≤ ρ^3*(q/Z^200)^2*T) :
    |((rect P (Z^200) A B).card:ℝ)/Z^200-c*(A*B)| ≤
      2*δ*(A*B)+(11*A*B*ρ+cost A B C/Z^7) := by
  have hz := zero_lt_one.trans_le hr.one
  have hq := hr.pos
  have hl : 2*c ≤ Z^200 := by
    have hh := pow_le_pow_right₀ hr.one (show 1 ≤ (200:ℕ) by decide)
    rw [pow_one] at hh
    linarith [hr.c]
  have hf := ceil_fine hr.one
  have hw := corner_loss hr hf hT hδ hZ'
  refine sandwich hP hq (by positivity) hA hB ht he hf.pos hw hδ hd hl ?_
  intro b hb hb' t
  have hh := of_severity (by positivity : 0 < (q:ℝ)/Z^200) ht (zero_lt_one.trans_le (gone hq))
    hρ (by linarith : 0 < b) hb' hs
  exact normalized hu hr ha hA hB h₁ h₂ hT hf rfl rfl hh
    (hw.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    (label_span hr hT hc hZ hb') t

theorem unsigned (ha : IsCoprime a (q:ℤ)) (hP : ArcTest α s (c/Z^200) P)
    (he : T = |(q:ℝ)*α-a| * (A*Z^200)*(B*Z^200)) (ht : 0 < T) (hT : T ≤ C*Z)
    (hs : 2*c*(g q)^3 ≤ ρ^3*(q/Z^200)^2*T) :
    |((rect P (Z^200) A B).card:ℝ)/Z^200-c*(A*B)| ≤
      2*δ*(A*B)+(11*A*B*ρ+cost A B C/Z^7) := by
  rcases le_total 0 ((q:ℝ)*α-a) with hl|hl
  · rw [abs_of_nonneg hl] at he
    exact positive hu hr hA hB h₁ h₂ hc hρ hδ hd hZ hZ' ha hP he ht hT hs
  rw [abs_of_nonpos hl] at he
  apply positive hu hr hA hB h₁ h₂ hc hρ hδ hd hZ hZ' ha.neg_left (direction hP) _ ht hT hs
  rw [Int.cast_neg,mul_neg]
  linarith only [he]

end Drift

end BeyondBox.Pairs
