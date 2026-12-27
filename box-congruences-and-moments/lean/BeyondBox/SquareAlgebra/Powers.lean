module

public import BeyondBox.SquareAlgebra.Model
public import BeyondBox.SquareAlgebra.Residues

/-!
# Powers of point sets with a common remainder
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron MvPolynomial Real

variable {s : ℕ} {ok : ℝ → Triple → Prop} {κ C H : ℝ} {n : ℕ}
  {x : Fin s → Triple} {q : Fin s → ℕ}

def BranchSize (ok : ℝ → Triple → Prop) : Prop := ∀ H x, ok H x →
    0 < -R x.1 x.2.1 x.2.2 ∧ ((-R x.1 x.2.1 x.2.2 : ℤ) : ℝ) ≤ 7200 * H ^ 9

structure Shared (ok : ℝ → Triple → Prop) (κ C H : ℝ) (n : ℕ)
    (x : Fin s → Triple) (q : Fin s → ℕ) : Prop where
  points : ∀ i, ok H (x i)
  scale : ∀ i, (q i : ℝ) ≤ C * H ^ κ
  eq : ∀ i, -R (x i).1 (x i).2.1 (x i).2.2 = (n : ℤ) * (q i : ℤ)^2

def Powers (s : ℕ) (ok : ℝ → Triple → Prop) (κ C H : ℝ) (t : Tuple s) : Prop :=
  ∃ (x : Fin s → Triple) (n : ℕ) (q : Fin s → ℕ), Shared ok κ C H n x q ∧ point x = t

theorem Shared.off_branch (h : Shared ok κ C H n x q)
    (hd : ∀ H x, ok H x → 0 < x.1) (hR : BranchSize ok) (i : Fin s) :
    eval (point x) (branchAt i) ≠ 0 := by
  have hh := h.points i
  have h₀ : ((x i).1 : ℚ) ≠ 0 := by exact_mod_cast (hd H _ hh).ne'
  have hr : R (x i).1 (x i).2.1 (x i).2.2 ≠ 0 := by
    intro he
    have hp := (hR H _ hh).1
    rw [he, neg_zero] at hp
    exact lt_irrefl _ hp
  have hr' : ((R (x i).1 (x i).2.1 (x i).2.2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hr
  rw [cast_R, R_eq _ _ _ h₀] at hr'
  rw [eval_branchAt]
  exact (mul_ne_zero_iff.mp hr').2

theorem Shared.pos (h : Shared ok κ C H n x q) (hR : BranchSize ok) (i : Fin s) :
    0 < n ∧ 0 < q i := by
  have hp := (hR H _ (h.points i)).1
  rw [h.eq i] at hp
  constructor
  · by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hp
  · by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hp

theorem Shared.bound (h : Shared ok κ C H n x q) (hs : 0 < s) (hR : BranchSize ok) :
    (n : ℝ) ≤ 7200 * H ^ 9 := by
  let i : Fin s := ⟨0,hs⟩
  have hl : n ≤ n * (q i)^2 :=
    Nat.le_mul_of_pos_right _ (pow_pos (h.pos hR i).2 _)
  have he := (hR H _ (h.points i)).2
  rw [h.eq i] at he
  apply le_trans (b := (n : ℝ) * (q i : ℝ)^2)
  · exact_mod_cast hl
  · simpa using he

theorem Shared.count (h : Shared ok κ C H n x q) (hs : 0 < s) (hR : BranchSize ok)
    (hH : 0 < H) (hC : 0 < C) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ ∃ i, Hits (x i) p) :
    (∑ p ∈ P, log (p : ℝ)) ≤ (9 + s * κ) * log H + log 7200 + s * log C := by
  refine support_bound P hH hC (h.pos hR ⟨0, hs⟩).1 (fun i => (h.pos hR i).2)
    (h.bound hs hR) h.scale ?_
  intro p hp
  obtain ⟨hpr, i, hi⟩ := hP p hp
  refine ⟨hpr, i, ?_⟩
  unfold Hits at hi
  rw [← dvd_neg, h.eq i] at hi
  exact_mod_cast hi

end BeyondBox.SquareAlgebra
