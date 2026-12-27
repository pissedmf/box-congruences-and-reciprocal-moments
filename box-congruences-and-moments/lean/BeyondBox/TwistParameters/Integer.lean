module

public import BeyondBox.TwistParameters.Box
public import BeyondBox.GranvilleTwists.Kernel
public import BeyondBox.TwistKummer.Radical

/-!
# Instantiation on signed integral values
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.GranvilleTwists
open scoped Classical

namespace BeyondBox.TwistParameters

/-- The denominator-free polynomial value on the chosen primitive vectors.
The radical estimates are stated before taking any square part. -/
structure Arithmetic (V : Type*) where
  n : ℕ
  degree : 6 ≤ n
  eval : V → ℤ
  height : V → ℝ
  size : RadicalBound.Growth height (fun v => (eval v).natAbs) n
  density : RadicalBound.Density height (fun v => (eval v).natAbs) n 2

namespace Arithmetic

variable {V : Type*} (U : Arithmetic V)

lemma nz (v : V) : U.eval v ≠ 0 :=
  Int.natAbs_pos.mp (U.size.pos v)

lemma size_bound (v : V) :
    |(U.eval v : ℝ)| ≤ exp U.size.cost * (U.height v)^U.n := by
  have hp : 0 < ((U.eval v).natAbs : ℝ) := by exact_mod_cast U.size.pos v
  have h := (Real.log_le_iff_le_exp hp).mp (U.size.upper v)
  rw [← Real.log_pow, Real.exp_add, Real.exp_log (pow_pos (U.size.height_pos v) _),
    mul_comm] at h
  simpa using h

lemma squares : TwistKummer.BoxBound U.height (fun v => (squarePart (U.eval v) : ℝ)) :=
  TwistKummer.square_box (k := fun v => (GranvilleTwists.kernel (U.eval v)).natAbs)
    (m := fun v => squarePart (U.eval v)) U.size U.density fun v => natAbs_decomp (U.eval v)

lemma box_finite (P : ℝ) : {v | U.height v ≤ P}.Finite := by
  obtain ⟨C, _, h⟩ := U.squares 1 zero_lt_one
  refine RadicalBound.finite_of_card_bound (B := C * (max 1 P)^((1:ℝ)) *
    (1 + (max 1 P)^2 / 1)) fun S hs => ?_
  exact h _ _ (le_max_left _ _) le_rfl S fun v hv =>
    ⟨le_trans (hs v hv) (le_max_right _ _), by
      change (1:ℝ) ≤ (squarePart (U.eval v) : ℝ)
      exact_mod_cast (show 1 ≤ squarePart (U.eval v) from part_pos (U.nz v))⟩

/-- The twist coordinate records the absolute size. Its sign is still that
of the original integral value. -/
def form : Form V where
  n := U.n
  degree := U.degree
  height := U.height
  value := fun v => U.eval v
  part := fun v => squarePart (U.eval v)
  twist := fun v => (GranvilleTwists.kernel (U.eval v)).natAbs
  growth := exp U.size.cost
  hpos := U.size.height_pos
  nonzero := fun v => part_pos (U.nz v)
  twist_min := fun v => by
    exact_mod_cast Int.natAbs_pos.mpr (kernel_squarefree (U.eval v)).ne_zero
  factor := fun v => by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (natAbs_decomp (U.eval v))
    simpa using h
  growth_pos := (exp_pos _).le
  homogeneous := U.size_bound
  box := fun P => (U.box_finite P).toFinset
  mem := by simp
  squares := U.squares

lemma high (hp : RadicalBound.Pointwise U.height (fun v => (U.eval v).natAbs) U.n 2) :
    TwistKummer.HighTail U.form.n U.form.height U.form.twist :=
  TwistKummer.high_tail (k := fun v => (GranvilleTwists.kernel (U.eval v)).natAbs)
    (m := fun v => squarePart (U.eval v)) U.size U.density hp (fun v => natAbs_decomp _)
    (lt_of_lt_of_le (by decide : 4 < 6) U.degree)

/-- The elementary congruence in the lattice test is exactly the condition on
the square part used by the kernel. -/
lemma passing (B : Finset V) (f : ℕ → V → Prop) (e : ℕ × ℕ) :
    Plane.passing B U.form.part f e = B.filter fun v =>
      ((e.1 * e.2 : ℕ) : ℤ)^2 ∣ U.eval v ∧ f e.1 v := by
  ext v
  rw [Plane.passing, mem_filter, mem_filter, sq_dvd_iff (U.nz v)]
  rfl

lemma sign (v : V) : 0 < GranvilleTwists.kernel (U.eval v) ↔ 0 < U.eval v := by
  have hs : 0 < (squarePart (U.eval v) : ℤ)^2 :=
    pow_pos (by exact_mod_cast part_pos (U.nz v)) _
  conv_rhs => rw [decomp (U.eval v)]
  exact (mul_pos_iff_of_pos_right hs).symm

end Arithmetic

end BeyondBox.TwistParameters
