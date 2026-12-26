module

public import BeyondBox.Drift.Bulk

/-!
# Bounding the drift by the approximation and using the cubic error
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

def drift (N A B α : ℝ) (r : ℚ) :=
  |(r.den:ℝ)*α-r.num| * (A*N)*(B*N)

theorem drift_pos (hi : Irrational α) (hn : 0 < N) (ha : 0 < A) (hb : 0 < B) (r : ℚ) :
    0 < drift N A B α r := by
  have hu : 0 < |(r.den:ℝ)*α-r.num| := by
    rw [mul_comm,abs_pos,sub_ne_zero]
    exact (hi.mul_natCast r.den_pos.ne').ne_int _
  unfold drift
  positivity

theorem drift_le (hz : 1 ≤ Z) (ha : 0 < A) (hb : 0 < B) (hc : A*B ≤ C)
    (hr : |α*r.den-r.num| ≤ 1/Z^399) :
    drift (Z^200) A B α r ≤ C*Z := by
  have hp := zero_lt_one.trans_le hz
  rw [drift,mul_comm (r.den:ℝ)]
  calc
    _ ≤ 1/Z^399 * (A*Z^200)*(B*Z^200) := by gcongr
    _ = A*B*Z := by field_simp
    _ ≤ _ := by gcongr

theorem drift_eq (hn : 0 < N) (A B α : ℝ) (r : ℚ) :
    ((r.den:ℝ)/N)^2 * drift N A B α r = A*B*severity α r := by
  rw [drift,mul_comm (r.den:ℝ) α,severity_rewrite]
  field_simp

theorem small (hu : Supply Z) (hr : Range Z C r.den) (hi : Irrational α)
    (hA : 0 < A) (hB : 0 < B) (h₁ : A ≤ C) (h₂ : B ≤ C) (h₃ : A*B ≤ C)
    (hc : 0 < c) (hρ : 0 < ρ) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (hZ : C+2*c ≤ Z) (hZ' : 2*C/δ < Z) (hP : ArcTest α s (c/Z^200) P)
    (hp : |α*r.den-r.num| ≤ 1/Z^399)
    (hs : 2*c/(ρ^3*(A*B))*g r.den^3 < severity α r) :
    |((rect P (Z^200) A B).card:ℝ)/Z^200-c*(A*B)| ≤
      2*δ*(A*B)+(11*A*B*ρ+cost A B C/Z^7) := by
  have hz := zero_lt_one.trans_le hr.one
  have hN : 0 < Z^200 := by positivity
  apply unsigned (T:=drift (Z^200) A B α r) hu hr hA hB h₁ h₂ hc hρ hδ hd hZ hZ' (reduced r) hP rfl
    (drift_pos hi hN hA hB r) (drift_le hr.one hA hB h₃ hp)
  rw [mul_assoc (ρ^3),drift_eq hN]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hs
  linarith only [hs]

end Drift

end BeyondBox.Pairs
