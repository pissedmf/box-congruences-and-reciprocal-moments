module

public import BeyondBox.Icosahedron.Quintic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Tactic.ComputeDegree

/-!
# Factor patterns in characteristics two and three
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron Polynomial

theorem f_one {K : Type*} [CommRing K] :
    fPoly (1 : K) 1 = X ^ 5 + X ^ 4 + C (-16) * X ^ 3 + X ^ 2 + C 33 * X + C 37 := by
  simp [fPoly, f, map_ofNat]
  ring

theorem f_mod_two :
    fPoly (1 : ZMod 2) 1 = X ^ 5 + X ^ 4 + X ^ 2 + X + 1 := by
  rw [f_one, show (-16 : ZMod 2) = 0 by decide, show (33 : ZMod 2) = 1 by decide,
    show (37 : ZMod 2) = 1 by decide]
  simp

theorem f_mod_three :
    fPoly (1 : ZMod 3) 1 = (X - 1) * (X + 1) * (X ^ 3 + X ^ 2 - 1) := by
  rw [f_one, show (-16 : ZMod 3) = -1 by decide, show (33 : ZMod 3) = 0 by decide,
    show (37 : ZMod 3) = 1 by decide]
  have he : (-2 : (ZMod 3)[X]) = 1 := by
    simpa [map_ofNat] using congrArg (C : ZMod 3 →+* (ZMod 3)[X])
      (show (-2 : ZMod 3) = 1 by decide)
  rw [show (X - 1) * (X + 1) * (X ^ 3 + X ^ 2 - 1 : (ZMod 3)[X]) =
      X ^ 5 + X ^ 4 - X ^ 3 + (-2) * X ^ 2 + 1 by ring, he]
  simp [sub_eq_add_neg]

theorem irreducible_three : Irreducible (X ^ 3 + X ^ 2 - 1 : (ZMod 3)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (X ^ 3 + X ^ 2 - 1 : (ZMod 3)[X]).natDegree = 3 by compute_degree!]
    decide
  · simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_one]
    decide

theorem irreducible_other : Irreducible (X ^ 3 - X ^ 2 + 1 : (ZMod 3)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (X ^ 3 - X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 3 by compute_degree!]
    decide
  · simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_one]
    decide

private abbrev g₂ : (ZMod 2)[X] := X ^ 5 + X ^ 4 + X ^ 2 + X

private theorem small_dvd (q : (ZMod 2)[X]) (hq : q.natDegree ≤ 2) (hq0 : q ≠ 0) :
    q ∣ g₂ ^ 2 := by
  have hx : X ∣ g₂ := ⟨X ^ 4 + X ^ 3 + X + 1, by unfold g₂; ring⟩
  have hy : (1 + X) ∣ g₂ := ⟨X ^ 4 + X, by unfold g₂; ring⟩
  have hz : (X + X ^ 2) ∣ g₂ := ⟨X ^ 3 + 1, by unfold g₂; ring⟩
  have hm : -(1 : (ZMod 2)[X]) = 1 := by
    simpa only [map_neg, map_one] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (-1 : ZMod 2) = 1 by decide)
  have ht : (2 : (ZMod 2)[X]) = 0 := by
    simpa [map_ofNat] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (2 : ZMod 2) = 0 by decide)
  have hs : (1 + X ^ 2) ∣ g₂ ^ 2 := by
    rw [show (1 + X ^ 2 : (ZMod 2)[X]) = (1 + X) ^ 2 by rw [add_sq, ht]; simp]
    exact pow_dvd_pow_of_dvd hy _
  have hw : (1 + X + X ^ 2) ∣ g₂ := by
    rw [show (1 + X + X ^ 2 : (ZMod 2)[X]) = 1 - X + X ^ 2 by
      rw [sub_eq_add_neg, ← neg_one_mul, hm, one_mul]]
    exact ⟨X * (1 + X) ^ 2, by unfold g₂; ring⟩
  have e := q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  have cases₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one] at e
  have hd : g₂ ∣ g₂ ^ 2 := dvd_pow_self _ (by decide)
  rcases cases₂ (q.coeff 0) with h₀ | h₀ <;>
    rcases cases₂ (q.coeff 1) with h₁ | h₁ <;>
    rcases cases₂ (q.coeff 2) with h₂ | h₂ <;>
    simp [h₀, h₁, h₂] at e
  · exact (hq0 e).elim
  · rw [e]
    exact pow_dvd_pow_of_dvd hx _
  · rw [e]
    exact hx.trans hd
  · rw [e]
    exact hz.trans hd
  · rw [e]
    exact one_dvd _
  · rw [e]
    exact hs
  · rw [e]
    exact hy.trans hd
  · rw [e]
    exact hw.trans hd

theorem irreducible_five :
    Irreducible (X ^ 5 + X ^ 4 + X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hd : (g₂ + 1).natDegree = 5 := by unfold g₂; compute_degree!
  have hm : (g₂ + 1).Monic := by unfold g₂; monicity!
  have h1 : g₂ + 1 ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hd
    contradiction
  apply (hm.irreducible_iff_degree_lt h1).mpr
  intro q hq h
  rw [hd, ← natDegree_le_iff_degree_le] at hq
  have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero hm.ne_zero h
  have hq2 := small_dvd q hq hq0
  apply isUnit_of_dvd_one
  rw [show (1 : (ZMod 2)[X]) = (g₂ + 1) * (1 - g₂) + g₂ ^ 2 by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) hq2

theorem irreducible_mod_two : Irreducible (fPoly (1 : ZMod 2) 1) :=
  f_mod_two.symm ▸ irreducible_five

end BeyondBox.SquareAlgebra
