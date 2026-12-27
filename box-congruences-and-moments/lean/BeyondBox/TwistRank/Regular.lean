module

public import BeyondBox.TwistRank.Projective

/-!
# The common regular affine chart for the full stabilizer
-/

@[expose] public section

noncomputable section

open Polynomial Filter
open scoped Classical

namespace BeyondBox.TwistRank

open BeyondBox.TwistKummer

variable {g : ℕ} {F : BinaryForm g}

/-- Remove all affine branch points and the entire orbit through infinity. -/
def safe (F : BinaryForm g) (x : ℚ) :=
  (Mobius.affine F).eval x ≠ 0 ∧ ∀ M : Mobius, M.Equivalent F F → M.den.eval x ≠ 0

theorem safe_cofinite (F : BinaryForm g) (hg : 2 ≤ g) : ∀ᶠ x in cofinite, safe F x := by
  let : Finite (Stabilizer F) := Stabilizer.finite_of_genus F hg
  have hall : ∀ᶠ x in cofinite, ∀ i : Stabilizer F, i.matrix.den.eval x ≠ 0 :=
    eventually_all.mpr fun i => eventually_cofinite_not_isRoot i.matrix.den_ne
  filter_upwards [hall, eventually_cofinite_not_isRoot (Mobius.regular F).nonzero]
    with x hx hf
  refine ⟨hf,?_⟩
  intro M he
  obtain ⟨y,hy⟩ := (Stabilizer.of_equiv M he).matrix.has_value
    (hx (Stabilizer.of_equiv M he))
  rw [Stabilizer.represent he] at hy
  exact hy.1

theorem safe_value {x : ℚ} (hx : safe F x) : F.value x.num x.den ≠ 0 := by
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hne : (F.value x.num x.den : ℚ) ≠ 0 := by
    rw [F.evaluate]
    exact mul_ne_zero hx.1 (pow_ne_zero _ hd)
  exact_mod_cast hne

theorem safe_image {x y : ℚ} {M : Mobius} (he : M.Equivalent F F)
    (hx : safe F x) (hxy : M.At x y) : safe F y := by
  constructor
  · obtain ⟨-,a,ha,he'⟩ := he
    have h := M.eval_pull F hxy
    rw [he',eval_mul,eval_C] at h
    exact left_ne_zero_of_mul (h ▸ mul_ne_zero (pow_ne_zero _ ha) hx.1)
  · intro N hn
    have hd := hx.2 _ (he.trans hn)
    rw [(N.compose_at M hxy).2] at hd
    exact left_ne_zero_of_mul hd

abbrev Regular (F : BinaryForm g) := {x : ℚ // safe F x}

namespace Stabilizer

theorem exists_regular (i : Stabilizer F) (x : Regular F) :
    ∃ y : Regular F, i.matrix.At x y := by
  obtain ⟨y,hy⟩ := i.matrix.has_value (x.property.2 _ i.same)
  exact ⟨⟨y,safe_image i.same x.property hy⟩,hy⟩

def send (i : Stabilizer F) (x : Regular F) : Regular F := (i.exists_regular x).choose

theorem sends (i : Stabilizer F) (x : Regular F) :
    i.matrix.At x (i.send x) := (i.exists_regular x).choose_spec

theorem identity_action (F : BinaryForm g) : ∃ i : Stabilizer F, ∀ x, i.send x = x := by
  let h := Mobius.equivalent_refl F
  refine ⟨of_equiv Mobius.identity h,?_⟩
  intro x
  have e := (of_equiv Mobius.identity h).sends x
  rw [represent h] at e
  apply Subtype.ext
  exact Mobius.identity.unique e (by simp [Mobius.At,Mobius.identity,Mobius.num,Mobius.den])

theorem compose_action (i j : Stabilizer F) :
    ∃ k : Stabilizer F, ∀ x, j.send (i.send x) = k.send x := by
  let h := i.same.trans j.same
  refine ⟨of_equiv _ h,?_⟩
  intro x
  have e := (of_equiv _ h).sends x
  rw [represent h] at e
  exact Subtype.ext ((j.matrix.compose i.matrix).unique
    (j.matrix.at_compose i.matrix (i.sends x) (j.sends _)) e)

end Stabilizer
end BeyondBox.TwistRank
