module

public import BeyondBox.Drift.Sandwich

/-!
# The split and grid parameters in terms of the arithmetic obstruction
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

variable {b : ℝ}

theorem of_severity (hA : 0 < A) (hT : 0 < T) (hg : 0 < B) (hρ : 0 < ρ)
    (hb : 0 < b) (hu : b ≤ 2*c)
    (he : 2*c*B^3 ≤ ρ^3*A^2*T) :
    Split T (b*A) (ρ*A/B) := by
  refine ⟨hT,by positivity,by positivity,?_⟩
  rcases le_total B (ρ*A) with hl|hl
  · exact Or.inl ((one_le_div hg).mpr hl)
  right
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hg
  apply le_of_mul_le_mul_left _ hρ
  calc
    _ = ρ*A*(b*B^3) := by ring
    _ ≤ B*(2*c*B^3) := by gcongr
    _ ≤ B*(ρ^3*A^2*T) := mul_le_mul_of_nonneg_left he hg.le
    _ = _ := by ring

theorem label_span (r : Range Z C q) (hT : T ≤ C*Z) (hc : 0 < c)
    (hcZ : C+2*c ≤ Z) (hb : b ≤ 2*c) :
    T + b*(q/Z^200) ≤ Z^3 := by
  have hz := zero_lt_one.trans_le r.one
  have hp := zero_lt_one.trans_le r.c
  have hi : (q:ℝ)/Z^200 ≤ Z^2 := by
    rw [div_le_iff₀ (by positivity),← pow_add]
    exact r.hi
  calc
    _ ≤ C*Z^2+2*c*Z^2 :=
      add_le_add (hT.trans (mul_le_mul_of_nonneg_left (by nlinarith [r.one]) hp.le))
        (mul_le_mul hb hi (by positivity) (by positivity))
    _ = (C+2*c)*Z^2 := by ring
    _ ≤ Z*Z^2 := mul_le_mul_of_nonneg_right hcZ (sq_nonneg _)
    _ = _ := by ring

theorem corner_loss (r : Range Z C q) (hf : Fine Z J) (hT : T ≤ C*Z)
    (hδ : 0 < δ) (hd : 2*C/δ < Z) :
    2*T/J < δ*(q/Z^200) := by
  have hz := zero_lt_one.trans_le r.one
  have hp := zero_lt_one.trans_le r.c
  have hq := r.pos
  calc
    _ ≤ 2*(C*Z)/Z^10 := by have := hf.pos; have := hf.lo; gcongr
    _ = 2*C/Z^9 := by field_simp
    _ < δ*Z/Z^9 := (div_lt_div_of_pos_right
        (by rw [mul_comm δ]; exact (div_lt_iff₀ hδ).mp hd) (by positivity))
    _ = δ*(Z^192/Z^200) := by field_simp
    _ ≤ _ := by
      have he := (pow_le_pow_right₀ r.one (show 192 ≤ (199:ℕ) by decide)).trans r.lo
      gcongr

end Drift

end BeyondBox.Pairs
