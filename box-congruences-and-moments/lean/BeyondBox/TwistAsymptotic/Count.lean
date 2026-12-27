module

public import BeyondBox.TwistAsymptotic.HeightLaw
public import BeyondBox.TwistAsymptotic.OnePoint
public import BeyondBox.TwistAsymptotic.Factors
public import BeyondBox.TwistAsymptotic.Salberger

/-!
# The actual count with normalized canonical height
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- An auxiliary box constant. Every admissible choice gives the same
count by the exact membership theorem. -/
def canonicalC (A B : ℤ) : ℝ :=
  if h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 then (canonical_data h).choose else 0

def rows (A B : ℤ) := pointRows A B (canonicalHeight A B) (canonicalC A B)

def occupied (A B : ℤ) (α X : ℝ) : Finset ℕ :=
  (positiveTwists X).filter fun d =>
    (pointRows A B (canonicalHeight A B) (canonicalC A B) α X d).Nonempty

def countN (A B : ℤ) := N A B (canonicalHeight A B) (canonicalC A B)

def countA (A B : ℤ) := directionCount A B (canonicalHeight A B) (canonicalC A B)

theorem countN_eq (A B : ℤ) (α X : ℝ) :
    countN A B α X = ((occupied A B α X).card : ℝ) := by
  rw [countN, N, twists, sum_boole, occupied]

variable {A B : ℤ} {d : ℕ} {α X K : ℝ}

theorem height_data (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    HeightData A B (canonicalHeight A B) (canonicalC A B) := by
  rw [canonicalC, dite_eq_left h]
  exact (canonical_data h).choose_spec.2.1

theorem height_upper (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (d : ℕ) (x : ℚ) :
    canonicalHeight A B d x ≤ Real.log (naive x) / 2 + canonicalC A B := by
  rw [canonicalC, dite_eq_left h]
  exact (canonical_data h).choose_spec.2.2 d x

theorem occupied_iff (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    d ∈ occupied A B α X ↔ 0 < d ∧ (d : ℝ) ≤ X ∧ Squarefree d ∧
      ∃ x y : ℚ, (d : ℚ) * y ^ 2 = x ^ 3 + A * x + B ∧
        0 < canonicalHeight A B d x ∧ canonicalHeight A B d x ≤ (1 / 8 + α) * Real.log d := by
  rw [occupied, mem_filter]
  constructor
  · rintro ⟨hd, x, hx⟩
    obtain ⟨hp, hu, hs⟩ := positiveTwists_mem.mp hd
    obtain ⟨⟨y, hy⟩, hc⟩ := (pointRows_mem (height_data h) hd).mp hx
    exact ⟨hp, hu, hs, x, y, hy, hc⟩
  · rintro ⟨hp, hu, hs, x, y, hy, hc⟩
    have hd := positiveTwists_mem.mpr ⟨hp, hu, hs⟩
    exact ⟨hd, x, (pointRows_mem (height_data h) hd).mpr ⟨⟨y, hy⟩, hc⟩⟩

/-- The two exponent parameters are fixed by the rational factors of f. -/
def predicted (A B : ℤ) (K α X : ℝ) : ℝ :=
  K * poly (factorCount A B + 1) (branchCount A B) (4 * α) * mainScale (factorCount A B + 1) X

theorem predicted_pos (hk : 0 < K) (hα : 0 < α) (hu : α ≤ 1 / 8) (hx : 1 < X) :
    0 < predicted A B K α X := by
  have hn : 0 < factorCount A B := factors_pos A B
  exact mul_pos (mul_pos hk (poly_pos hn (branchCount_le A B)
    (show 0 < 4 * α by positivity) (by linarith))) (mainScale_pos _ hx)

theorem canonical_salberger (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (s : UniformSurfaceBound) : SalbergerBound A B :=
  salberger_of_uniform (by exact_mod_cast h) s

end BeyondBox.TwistAsymptotic
