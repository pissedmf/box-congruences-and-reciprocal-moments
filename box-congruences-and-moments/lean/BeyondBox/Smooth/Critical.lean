module

public import BeyondBox.Smooth.Gradient

/-!
# Projected origins of bounded paths are critical values

At a path of exact degree a, tangent vectors to the coefficient
equations have degree at most a. Their evaluations at the origin
cannot span any projection to h coordinates.
-/

@[expose] public section

noncomputable section

open Finset Matrix Polynomial
open scoped Classical

namespace BeyondBox.Smooth

variable {σ η F : Type*} [Fintype σ] [Fintype η] [DecidableEq σ] [DecidableEq η]
  [Field F] {G : σ → MvPolynomial (σ ⊕ η) F} {d : σ → ℕ}
  {f : (σ ⊕ η) → F[X]} {a : ℕ}

theorem nonsingular {M : Matrix σ (σ ⊕ η) F[X]} {U : Matrix (σ ⊕ η) σ F[X]}
    {B : Matrix (σ ⊕ η) η F[X]} (hu : M * U = 1) (hb : M * B = 0)
    (π : η → σ ⊕ η) (hp : ∀ i j, (B (π i) j).eval 0 = if i = j then 1 else 0) :
    (fromCols U B).det ≠ 0 := by
  let T : Matrix η (σ ⊕ η) F[X] := Matrix.of (fun i k => if k = π i then 1 else 0)
  have ht : (T * B).det ≠ 0 := by
    refine Jacobian.nonsingular fun i j => ?_
    simpa [T,Matrix.mul_apply] using hp i j
  intro hz
  apply ht
  rw [← split_det hu hb,hz,mul_zero]

theorem critical [IsAlgClosed F] (hG : SmoothData G d) (he : On G f)
    (ha : (a : F) ≠ 0) (hb : ∀ i, (f i).natDegree ≤ a) (hn : ∃ i, (f i).natDegree = a)
    (π : η → σ ⊕ η) (B : Matrix (σ ⊕ η) η F[X])
    (hc : ∀ i j, (B i j).natDegree ≤ a)
    (hp : ∀ i j, (B (π i) j).eval 0 = if i = j then 1 else 0) :
    along G f * B ≠ 0 := by
  intro hz
  have ha' : 0 < a := Nat.pos_of_ne_zero (fun e => ha (by simp [e]))
  obtain ⟨U,hu⟩ := affine hG he
  obtain ⟨T,hT⟩ := infinity hG he ha' hb hn
  refine no_lift hu hz (nonsingular hu hz π hp) (motion he) ?_ hc ?_
    T (fun i => (d i - 1) * a) ?_ ?_ hT
  · obtain ⟨i,hi⟩ := hn
    exact fun h => (Jacobian.leading (show ((f i).natDegree : F) ≠ 0 by rwa [hi])).1
      (congrFun h i)
  · intro i
    have hi := hb i
    exact (natDegree_derivative_le _).trans_lt (by omega)
  · rw [← sum_mul]
    refine Nat.mul_le_mul_right _ ?_
    have hw := hG.weight
    have he' : ∑ i, d i = ∑ i, (1 + (d i - 1)) :=
      sum_congr rfl fun i _ => by have := hG.positive i; omega
    rw [he',sum_add_distrib] at hw
    simpa using hw
  · exact fun i j => degree_subst hb (diff_le (hG.degree i) j)

end BeyondBox.Smooth
