module

public import BeyondBox.Centers.Products

/-!
# The frequency tail has a quadratic term and a truncated linear term
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

theorem thin_bound (ha : Quality α θ A) (hm : 0 < m) (hN : 0 < N)
    (he : 8 ≤ E) (he' : 2*(E:ℝ) ≤ cap θ A m N) :
    ((thin α m N E).card:ℝ) ≤ 8*m/(E:ℝ)^2 + 7*cap θ A m N/E := by
  let W := cap θ A m N
  let X := ⌊m*(N:ℝ)/E⌋₊
  let l := 8/((N:ℝ)*E)
  have hx : (X:ℝ) ≤ m*(N:ℝ)/E := Nat.floor_le (by positivity)
  have hw := ha.cap_pos hm hN
  have he0 : (8:ℝ) ≤ E := by exact_mod_cast he
  have hn0 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have he1 : 0 < (E:ℝ) := by linarith
  have hl : 0 < l := by unfold l; positivity
  have hu : l ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have he2 : 1 ≤ W/E := (one_le_div he1).mpr (by unfold W; linarith)
  have hb : X*l ≤ 8*m/(E:ℝ)^2 := (mul_le_mul_of_nonneg_right hx hl.le).trans_eq
    (by unfold l; field_simp)
  by_contra! hf
  change _ < Arc.count α _ l X at hf
  have ht : 7*(W/E) < |Arc.count α (-4/((N:ℝ)*E)) l X - X*l| := by
    unfold W
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    rw [← mul_div_assoc]
    linarith
  obtain ⟨r,hd,hz⟩ := short he2 hl hu ht
  have hd' : (r.den:ℝ) ≤ m*(N:ℝ)/W :=
    hd.trans ((div_le_div_of_nonneg_right hx (by linarith)).trans_eq (by field_simp))
  have hz' : |α*r.den-r.num| ≤ 8/(N*W) := hz.trans_eq (by unfold l; field_simp)
  have h := ha.restrict hm hN hw r.den_pos hd' hz'
  linarith

theorem tail (ha : Quality α θ A) (hm : 0 < m) (hN : 0 < N) (he : 0 < E)
    (hl : Loss m N B) :
    ((large α m N E).card:ℝ) ≤
    64*B*((m:ℝ)/E^2 + if (E:ℝ) ≤ cap θ A m N then cap θ A m N/E else 0) := by
  have hp := ha.cap_pos hm hN
  have hb := hl.one
  have hE : 0 < (E:ℝ) := by positivity
  have hh : 0 ≤ (if (E:ℝ) ≤ cap θ A m N then cap θ A m N/E else 0) := by
    split <;> positivity
  by_cases ht : (large α m N E).Nonempty
  · have hw := large_limit ha hm hN he ht
    rw [ite_eq_left (by linarith : (E:ℝ) ≤ cap θ A m N)]
    by_cases h : 8 ≤ E
    · refine (reduce hN he hl α).trans ((mul_le_mul_of_nonneg_right
        (thin_bound ha hm hN h hw) (by linarith : 0 ≤ B)).trans ?_)
      rw [mul_div_assoc,mul_div_assoc]
      linarith [show 0 ≤ B*((m:ℝ)/E^2) by positivity,show 0 ≤ B*(cap θ A m N/E) by positivity]
    have h' : (E:ℝ) < 8 := by exact_mod_cast lt_of_not_ge h
    have hs := card_filter_le (segmentN m) (fun j : ℕ => E ≤ depth (α*j) N)
    rw [segment_card] at hs
    refine (Nat.cast_le (α:=ℝ) |>.mpr hs).trans ?_
    rw [mul_add]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show (E:ℝ)^2 ≤ 64*B by nlinarith)
      (Nat.cast_nonneg (α:=ℝ) m)]
  rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero]
  positivity

end Centers

end BeyondBox.Pairs
