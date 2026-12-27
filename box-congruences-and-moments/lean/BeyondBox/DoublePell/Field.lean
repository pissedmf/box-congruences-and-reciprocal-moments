module

public import BeyondBox.DoublePell.Lower

/-!
# Rational coordinates and the norm-two assumption
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {d : ℕ} {α b : ℝ} {r : ℚ}

theorem rat_clear (r : ℚ) : (r.num : ℝ) = r.den * (r : ℝ) := by
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  rw [Rat.cast_def]
  field_simp

theorem clear_pair (d : ℕ) (x y : ℚ) :
    ∃ (D : ℕ) (w : ℤ√(d : ℤ)), 0 < D ∧
      posEmb w = D * ((x : ℝ) + Real.sqrt d * y) ∧
      negEmb w = D * ((x : ℝ) - Real.sqrt d * y) := by
  refine ⟨x.den*y.den,⟨x.num*y.den,y.num*x.den⟩,Nat.mul_pos x.den_pos y.den_pos,?_,?_⟩
  · rw [posEmb_def]
    dsimp
    push_cast
    rw [rat_clear x,rat_clear y]
    ring
  · rw [negEmb_def]
    dsimp
    push_cast
    rw [rat_clear x,rat_clear y]
    ring

/-- The order-denominator presentation is precisely membership in the real quadratic field. -/
theorem inField_iff : InField d α ↔ ∃ x y : ℚ, α = (x : ℝ) + Real.sqrt d * y := by
  constructor
  · rintro ⟨D,w,hD,hw⟩
    refine ⟨(w.re : ℚ)/D, (w.im : ℚ)/D, ?_⟩
    rw [posEmb_def] at hw
    push_cast
    field_simp
    linarith
  · rintro ⟨x,y,rfl⟩
    obtain ⟨D,w,hD,hw,_⟩ := clear_pair d x y
    exact ⟨D,w,hD,hw⟩

/-- A rational-coordinate norm-two element. -/
def NormTwo (d : ℕ) : Prop := ∃ x y : ℚ, x^2 - (d : ℚ)*y^2 = 2

theorem NormTwo.clear (hw : NormTwo d) :
    ∃ (D : ℤ) (w : ℤ√(d : ℤ)), D ≠ 0 ∧ posEmb w * negEmb w = 2 * (D : ℝ)^2 := by
  obtain ⟨x,y,hxy⟩ := hw
  obtain ⟨D,w,hD,hp,hn⟩ := clear_pair d x y
  refine ⟨D,w,by positivity,?_⟩
  have he : (x : ℝ)^2 - (d : ℝ)*(y : ℝ)^2 = 2 := by exact_mod_cast hxy
  rw [hp,hn,Int.cast_natCast]
  linear_combination (D : ℝ)^2 * he -
    (D : ℝ)^2 * (y : ℝ)^2 * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)

/-- Common-denominator data for the two split coordinates. -/
structure NormPair (d : ℕ) (α : ℝ) where
  w : ℤ√(d : ℤ)
  e : ℤ√(d : ℤ)
  D : ℤ
  A : ℤ
  k : ℤ
  dne : D ≠ 0
  kne : k ≠ 0
  norm : posEmb w * negEmb w = 2 * (D : ℝ)^2
  rel : (A : ℝ) * α * posEmb e^2 = k * Real.sqrt d * posEmb w^2

theorem norm_pair_exists (hs : ¬ IsSquare d) (hw : NormTwo d) (hr : 0 < r)
    (hb : InField d b) (hb0 : b ≠ 0) (he : α = (r : ℝ) * Real.sqrt d * b^2) :
    Nonempty (NormPair d α) := by
  obtain ⟨D,w,hd,hw'⟩ := hw.clear
  obtain ⟨H,B,hH,hB⟩ := hb
  let J : ℤ := B.re^2 - (d : ℤ)*B.im^2
  have hn : (J : ℝ) = posEmb B * negEmb B := (emb_mul B).symm
  have hJ : J ≠ 0 := by
    have hB' : posEmb B ≠ 0 := by rw [hB]; exact mul_ne_zero (by positivity) hb0
    have h := norm_ge_one hs hB'
    intro h0
    rw [← abs_mul,← hn,h0,Int.cast_zero,abs_zero] at h
    exact one_ne_zero (le_antisymm h zero_le_one)
  have hr' : r.num ≠ 0 := by
    have hden := r.den_pos
    have he' : (r.num : ℝ) ≠ 0 := by rw [rat_clear]; positivity
    exact_mod_cast he'
  refine ⟨⟨w, w * star B, D, (r.den : ℤ)*(H : ℤ)^2,r.num*J^2,hd,
    mul_ne_zero hr' (pow_ne_zero _ hJ),hw',?_⟩⟩
  rw [map_mul,posEmb_star,he]
  push_cast
  rw [rat_clear,hn,hB]
  ring

end BeyondBox.DoublePell
