module

public import BeyondBox.SphereCaps.Round
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Positive definite rational forms in three variables
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereCaps

abbrev Vec (R : Type) := Fin 3 → R
abbrev Poly (R : Type) [CommSemiring R] := MvPolynomial (Fin 3) R

/-- The matrix need not be symmetric. Only its quadratic function matters. -/
structure Form where
  a : Fin 3 → Fin 3 → ℚ
  pos : ∀ x : Vec ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, (a i j : ℝ) * x i * x j

namespace Form

variable (Q : Form) {F : Type} [CommRing F] [Algebra ℚ F]

def q (x : Vec F) : F :=
  ∑ i, ∑ j, algebraMap ℚ F (Q.a i j) * x i * x j

def grad (x : Vec F) (i : Fin 3) : F :=
  ∑ j, (algebraMap ℚ F (Q.a i j) + algebraMap ℚ F (Q.a j i)) * x j

@[simp] theorem q_zero : Q.q (0 : Vec F) = 0 := by simp [q]

theorem q_pos {x : Vec ℝ} (hx : x ≠ 0) : 0 < Q.q x := by
  exact Q.pos x hx

theorem q_nonneg (x : Vec ℝ) : 0 ≤ Q.q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  exact (Q.q_pos hx).le

theorem q_scale (a : F) (x : Vec F) : Q.q (fun i => a * x i) = a ^ 2 * Q.q x := by
  simp only [q, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem q_add (x y : Vec F) :
    Q.q (x + y) = Q.q x + Q.q y + ∑ i, Q.grad x i * y i := by
  simp only [q, grad, Pi.add_apply, add_mul, mul_add, sum_add_distrib, sum_mul]
  have he : (∑ i, ∑ j, algebraMap ℚ F (Q.a i j) * x i * y j) =
      ∑ i, ∑ j, algebraMap ℚ F (Q.a j i) * x j * y i := sum_comm
  have he' : (∑ i, ∑ j, algebraMap ℚ F (Q.a i j) * y i * x j) =
      ∑ i, ∑ j, algebraMap ℚ F (Q.a i j) * x j * y i :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he, he']
  ring

theorem q_sub (x y : Vec F) :
    Q.q (x - y) = Q.q x + Q.q y - ∑ i, Q.grad y i * x i := by
  have he := Q.q_add y (-x)
  have hn (z : Vec F) : Q.q (-z) = Q.q z := by simp [q]
  rw [show x - y = -(y + -x) by abel, hn, he, hn]
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib]
  ring

theorem grad_nonzero {x : Vec ℝ} (hx : x ≠ 0) : Q.grad x ≠ 0 := by
  intro h
  have ht := Q.q_sub x x
  simp [h] at ht
  linarith [Q.q_pos hx]

variable {L : Type} [CommRing L] [Algebra ℚ L]

theorem q_map (f : F →ₐ[ℚ] L) (x : Vec F) :
    f (Q.q x) = Q.q (fun i => f (x i)) := by simp [q]

theorem q_rat (x : Vec ℚ) : algebraMap ℚ F (Q.q x) =
    Q.q (fun i => algebraMap ℚ F (x i)) := by simp [q]

theorem q_rat_real (x : Vec ℚ) : (Q.q (F := ℚ) x : ℝ) = Q.q (fun i => (x i : ℝ)) := by
  exact Q.q_rat (F := ℝ) x

theorem q_rat_complex (x : Vec ℚ) : (Q.q (F := ℚ) x : ℂ) = Q.q (fun i => (x i : ℂ)) := by
  exact Q.q_rat (F := ℂ) x

theorem q_real_complex (x : Vec ℝ) : (Q.q (F := ℝ) x : ℂ) = Q.q (fun i => (x i : ℂ)) :=
  Q.q_map (IsScalarTower.toAlgHom ℚ ℝ ℂ) x

def round : Form where
  a := fun i j => if j = i then 1 else 0
  pos := by
    intro x hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    simp only [Pi.zero_apply] at hi
    simp only [apply_ite ((↑) : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, ite_mul, one_mul,
      zero_mul, sum_ite_eq', mem_univ, ite_true]
    exact sum_pos' (fun i _ => mul_self_nonneg (x i)) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩

@[simp] theorem q_round (x : Vec F) : round.q x = ∑ i, x i ^ 2 := by
  simp [q, round, ite_mul, sq]

end Form

end BeyondBox.SphereCaps
