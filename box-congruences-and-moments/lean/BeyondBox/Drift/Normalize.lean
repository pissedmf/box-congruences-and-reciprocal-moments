module

public import BeyondBox.Drift.Estimate

/-!
# Uniformity of the error on fixed normalized rectangles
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

variable {ρ c : ℝ}

def cost (A B C : ℝ) := 64*C^2+2*C+A*B*(2+C)

theorem residual (r : Range Z C q) (hf : Fine Z J)
    (ht : 0 < T) (hT : T ≤ C*Z) :
    Z^200/q*g q*((2+T)/J) ≤ (2+C)/Z^7 := by
  have hp := zero_lt_one.trans_le r.one
  have hc := zero_lt_one.trans_le r.c
  have hg := gnn q
  have hq : (0:ℝ)<q := by exact_mod_cast r.pos
  calc
    _ ≤ Z^200/Z^199*Z*((2*Z+C*Z)/Z^10) := by
      have hj := hf.pos
      have h₁ := r.lo
      have h₂ := (gle _).trans r.tau
      have h₃ : (2:ℝ) ≤ 2*Z := by linarith [r.one]
      have h₄ := hf.lo
      gcongr
    _ = _ := by field_simp

theorem normalized (hu : Supply Z) (r : Range Z C q) (ha : IsCoprime a (q:ℤ))
    (hA : 0 < A) (hB : 0 < B) (h₁ : A ≤ C) (h₂ : B ≤ C)
    (hT : T ≤ C*Z) (hf : Fine Z J) (hL : L = c*(q/Z^200))
    (hz : z = ρ*(q/Z^200)/g q) (hh : Split T L z)
    (hw : 2*T/J ≤ L) (hs : T+L ≤ Z^3) (t : ℝ) :
    |actual a q J T (A*Z^200) (B*Z^200) t L / Z^200 - c*(A*B)| ≤
      11*A*B*ρ + cost A B C / Z^7 := by
  have hp := zero_lt_one.trans_le r.one
  have hq : 0 < (q:ℝ) := by exact_mod_cast r.pos
  have hg := zero_lt_one.trans_le (gone r.pos)
  have hx := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ Z^200)
  have hy := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ Z^200)
  have he := estimate_grid r ha (by positivity) (by positivity) hf.pos hx hy hh hu hw hs t
  have hi := budget_le r.one hf C
  have hj := rare_le r.one r.c hx hy
  have hk := mul_le_mul_of_nonneg_left (residual r hf hh.top hT)
    (show 0 ≤ A*B*Z^200 by positivity)
  have hl : A*Z^200*(B*Z^200)/q*L = c*(A*B)*Z^200 := by rw [hL]; field_simp
  have hm : A*Z^200*(B*Z^200)/q*g q*(11*z) = 11*A*B*ρ*Z^200 :=
    by rw [hz]; field_simp
  rw [hl,mul_add _ (11*z),hm] at he
  rw [div_sub' (by positivity : Z^200 ≠ 0),mul_comm (Z^200) (c*(A*B)),abs_div,abs_of_pos (by positivity :
    0 < Z^200),div_le_iff₀ (by positivity),cost]
  rw [show (2+C)/Z^7 = (2+C)*Z^193/Z^200 by field_simp] at hk
  rw [show (64*C^2+2*C+A*B*(2+C))/Z^7 =
    (64*C^2+2*C+A*B*(2+C))*Z^193/Z^200 by field_simp,add_mul,
    div_mul_cancel₀ _ (by positivity)]
  rw [show A*B*Z^200*((2+C)*Z^193/Z^200) =
    A*B*((2+C)*Z^193) by field_simp] at hk
  simp only [div_eq_mul_inv] at he hk hj ⊢
  linarith only [he,hi,hj,hk]

end Drift

end BeyondBox.Pairs
