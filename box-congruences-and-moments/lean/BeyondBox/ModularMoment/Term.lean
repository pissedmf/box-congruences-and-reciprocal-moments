module

public import BeyondBox.ModularMoment.Supply

/-!
# Comparison with a complete period after divisibility reduction
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

variable {R N X Y : ℝ} {q H d m n : ℕ} {a c : ℤ}

theorem deviation {x y f u v U V : ℝ} (hf : 0 ≤ f)
    (h : u = f*v) (hx : |x-u| ≤ U) (hy : |y-v| ≤ V) :
    |x - f*y| ≤ U + f*V := by
  refine (abs_sub_le x u _).trans (add_le_add hx ?_)
  rw [h, ← mul_sub, abs_mul,abs_of_nonneg hf,abs_sub_comm v]
  exact mul_le_mul_of_nonneg_left hy hf

namespace Supply

variable (s : Supply R N q H)
include s

theorem term_cost (hd : d ∣ q) (hs : (d:ℝ) ≤ R^8)
    (hX : X ≤ R*N) (hy : 0 ≤ Y) (hY : Y ≤ R*N) :
    7*(1/R^20)*(R*N)^2/((q/d:ℕ):ℝ) +
      X*Y/q^2 * (7*(1/R^20)*(q:ℝ)^2/((q/d:ℕ):ℝ)) ≤
      14/R^10*N^2/q := by
  have hp := s.pos
  have hr := zero_lt_one.trans_le s.large
  have hn := zero_lt_one.trans_le s.site
  have hd' := Nat.pos_of_dvd_of_pos hd hp
  have hl : X*Y ≤ (R*N)^2 := (mul_le_mul hX hY hy (by positivity)).trans_eq (sq _).symm
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hl (sq_nonneg (q:ℝ))) (by positivity))).trans ?_
  rw [Nat.cast_div_charZero hd]
  field_simp
  nlinarith only [hs]

theorem term (hd : d ∣ q) (hs : (d:ℝ) ≤ R^8)
    (a : ℤ) (hc : IsCoprime c ((q/d:ℕ):ℤ)) (hm : 0 < m) (hn : 0 < n)
    (hx : 0 ≤ X) (hX : X ≤ R*N) (hy : 0 ≤ Y) (hY : Y ≤ R*N) :
    |Hyperbola.count a c (q/d) 0 (X/m) 0 (Y/n) -
      X*Y/q^2 * Hyperbola.count a c (q/d) 0 ((q:ℝ)/m) 0 ((q:ℝ)/n)| ≤
      14/R^10*N^2/q := by
  obtain ⟨ρ,hρ,hρ',hc'⟩ := s.reduce hd hs a hc
  have hp := s.pos
  have he : (H:ℝ) ≤ 1/R^20*(R*N) := s.short.trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (zero_le_one.trans s.site) s.large) (by positivity))
  have he' : (H:ℝ) ≤ 1/R^20*q := s.short.trans
    (mul_le_mul_of_nonneg_left s.n_le (by positivity))
  have h₁ := rectangle_error s.side (div_nonneg hx (Nat.cast_nonneg m))
    ((div_le_self hx (Nat.one_le_cast.mpr hm)).trans hX)
    (div_nonneg hy (Nat.cast_nonneg n))
    ((div_le_self hy (Nat.one_le_cast.mpr hn)).trans hY)
    (by positivity) s.level he hρ hρ' hc'
  have h₂ := rectangle_error s.side
    (show (0:ℝ) ≤ (q:ℝ)/m by positivity)
    (div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hm))
    (show (0:ℝ) ≤ (q:ℝ)/n by positivity)
    (div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hn))
    (by positivity) s.level he' hρ hρ' hc'
  exact (deviation (f:=X*Y/q^2) (by positivity) (by field_simp) h₁ h₂).trans
    (s.term_cost hd hs hX hy hY)

end Supply

end BeyondBox.ModularMoment.Pair
