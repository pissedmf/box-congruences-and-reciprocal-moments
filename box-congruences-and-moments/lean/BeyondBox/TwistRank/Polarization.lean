module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Integral binary polarizations of determinant one
-/

@[expose] public section

noncomputable section

open Int
open scoped Classical

namespace BeyondBox.TwistRank

def quad (a b d x y : ℤ) : ℤ := a*x^2 + 2*b*x*y + d*y^2

/-- Binary reduction by a nearest-integer shear followed by a swap. -/
theorem represents_one (n : ℕ) (a b d : ℤ) (ha : 0 < a) (han : a ≤ n)
    (hdet : a*d - b^2 = 1) : ∃ x y : ℤ, quad a b d x y = 1 := by
  induction n generalizing a b d with
  | zero => omega
  | succ n ih =>
    by_cases h : a = 1
    · exact ⟨1, 0, by simp [quad,h]⟩
    have ha' : 2 ≤ a := by omega
    let t := (2*b + a) / (2*a)
    let b' := b - a*t
    let d' := a*t^2 - 2*b*t + d
    have hrem : 2*b' + a = (2*b+a) % (2*a) := by
      unfold b' t
      rw [Int.emod_def]
      ring
    have hb₁ : 0 ≤ 2*b' + a := by
      rw [hrem]
      exact Int.emod_nonneg _ (by omega)
    have hb₂ : 0 ≤ a - 2*b' := by
      have hmod := Int.emod_lt_of_pos (2*b+a) (show 0 < 2*a by omega)
      omega
    have hdet' : d'*a - b'^2 = 1 := by
      unfold d' b'
      linarith
    have hd₁ : 0 < d' := by
      by_contra! hh
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hh ha.le, sq_nonneg b']
    have hd₂ : d' < a := by
      by_contra! hh
      nlinarith [mul_nonneg hb₁ hb₂, mul_le_mul_of_nonneg_right hh ha.le]
    obtain ⟨x, y, he⟩ := ih d' b' a hd₁ (by omega) hdet'
    refine ⟨y - t*x, x, ?_⟩
    unfold quad at he ⊢
    unfold d' b' at he
    linarith

/-- An explicit oriented integral basis in which the Gram matrix is
the identity. Only the first diagonal entry and determinant are used. -/
theorem identity_basis (a b d : ℤ) (ha : 0 < a) (hdet : a*d - b^2 = 1) :
    ∃ x y z w : ℤ, x*w-y*z = 1 ∧ quad a b d x y = 1 ∧
      quad a b d z w = 1 ∧ a*x*z+b*(x*w+y*z)+d*y*w = 0 := by
  obtain ⟨x, y, h⟩ := represents_one a.toNat a b d ha (by omega) hdet
  refine ⟨x, y, -b*x-d*y, a*x+b*y, ?_, h, ?_, ?_⟩
  · unfold quad at h
    linarith
  · calc
      quad a b d (-b*x-d*y) (a*x+b*y) = (a*d-b^2) * quad a b d x y := by
        unfold quad
        ring
      _ = 1 := by rw [hdet, h, one_mul]
  · ring

end BeyondBox.TwistRank
