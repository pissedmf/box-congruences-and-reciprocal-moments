module

public import BeyondBox.TwistProjection.Axis
public import BeyondBox.TwistProjection.Estimate
public import BeyondBox.TwistProjection.Positive
public import BeyondBox.TwistProjection.Torsion
public import Mathlib.Data.Fintype.BigOperators

/-!
# A transverse pair of rational directions gives a counted ordered pair
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistProjection

open TwistAsymptotic TwistKummer.Geometric

variable {A B : ℤ} {h : 4*A^3+27*B^2 ≠ 0} {d : ℕ} {c X : ℝ}

namespace Coordinates

variable (D : Coordinates h d) {P Q : D.G}

/-- The order of the two directions matters. The first direction is
the one being charged to the Kummer pair count. -/
theorem charge (hd : d ∈ positiveTwists X) (hc : 0 < c)
    (hp : D.q P ≠ 0) (hb : D.H P ≤ c*Real.log d)
    (ho : Q ∉ axis D.q P) (hb' : D.H Q ≤ c*Real.log d) :
    ((d,D.x P),D.x Q) ∈ charged h c X := by
  have hq : D.q Q ≠ 0 := fun e => ho (kernel_axis P e)
  obtain ⟨y,hy,ep,hny⟩ := D.unbranched hp
  obtain ⟨z,hz,eq,hnz⟩ := D.unbranched hq
  obtain ⟨hdp,hdX,hs⟩ := positiveTwists_mem.mp hd
  let T : TwistKummer.Points (TwistKummer.cubic A B) Unit := {
    d := d
    x := fun i => Option.elim i (D.x P) fun _ => D.x Q
    y := fun i => Option.elim i y fun _ => z
    squarefree := Int.squarefree_natCast.mpr hs
    on_twist := by intro i; cases i; exact hy; exact hz
    nz := by intro i; cases i; exact hny; exact hnz }
  have hi : TwistKummer.Independent (evaluate h) T := by
    intro a n hn he
    rw [Fintype.sum_option,Fintype.sum_unique] at he
    change n • (a none • point h d (D.x P) y + a (some ()) • point h d (D.x Q) z) = 0 at he
    rw [ep,eq] at he
    have e : n • (a none • P + a (some ()) • Q) = 0 := Subtype.ext he
    obtain ⟨ha,hb₀⟩ := independent_of_outside hp ho _ _ _ hn e
    intro i
    cases i with
    | none => exact ha
    | some u => cases u; exact hb₀
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity : 0 < (d:ℝ)) hdX) hc.le
  rw [D.H_eq (D.nonzero_of_q hp)] at hb
  rw [D.H_eq (D.nonzero_of_q hq)] at hb'
  refine mem_image.mpr ⟨T,TwistKummer.mem_tuples.mpr ⟨hi,?_,?_,?_⟩,?_⟩
  · intro _
    change 0 < (d : ℤ)
    exact_mod_cast hdp
  · change |((d : ℤ) : ℝ)| ≤ X
    rw [Int.cast_natCast,abs_of_nonneg (by positivity : 0 ≤ (d : ℝ))]
    exact hdX
  · intro i
    cases i
    · exact hb.trans hl
    · exact hb'.trans hl
  · simp [projection,T]

theorem full_row (hd : d ∈ positiveTwists X) (hq : D.Quadratic) (x : ℚ) :
    x ∈ rescale (rows A B) c X 1 d ↔
      ∃ P : D.G, D.q P ≠ 0 ∧ D.x P = x ∧ D.H P ≤ c*Real.log d := by
  simpa only [Nat.cast_one,one_pow,div_one] using D.row_iff (c := c) hd hq 1 x

end Coordinates
end BeyondBox.TwistProjection
