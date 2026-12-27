module

public import BeyondBox.TwistRank.Transform

/-!
# Detecting a repeated branch at infinity during a change of coordinates
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.TwistRank

/-- A squarefree polynomial of homogeneous weight n. A putative square
divisor of positive weight k may have affine degree below k. This is what
tests multiplicity at infinity. -/
structure SquarefreeForm (F : ℚ[X]) (n : ℕ) : Prop where
  nonzero : F ≠ 0
  upper : F.natDegree ≤ n
  reduced : ∀ k : ℕ, ∀ A B : ℚ[X], A.natDegree ≤ k → B.natDegree + 2*k ≤ n →
    F = A^2*B → k = 0

namespace SquarefreeForm

variable {F : ℚ[X]} {n : ℕ}

theorem make (hf : Squarefree F) (hl : n ≤ F.natDegree + 1)
    (hu : F.natDegree ≤ n) : SquarefreeForm F n := by
  refine ⟨hf.ne_zero,hu,?_⟩
  intro k A B _ hb he
  have ha : IsUnit A := hf A ⟨B,by rw [← pow_two]; exact he⟩
  have hd := congrArg Polynomial.natDegree he
  have hle : (A^2*B).natDegree ≤ B.natDegree :=
    natDegree_mul_le.trans (by rw [natDegree_pow,natDegree_eq_zero_of_isUnit ha]; omega)
  omega

theorem lower (h : SquarefreeForm F n) : n ≤ F.natDegree+1 := by
  by_contra! hh
  have he := h.reduced 1 1 F (by simp) (by omega) (by simp)
  omega

theorem squarefree (h : SquarefreeForm F n) : Squarefree F := by
  rintro A ⟨B,hB⟩
  rw [← pow_two] at hB
  have hne : A^2*B ≠ 0 := hB ▸ h.nonzero
  have ha : A ≠ 0 := by intro hz; simp [hz] at hne
  have he := h.upper
  rw [hB,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    natDegree_pow] at he
  have hd := h.reduced A.natDegree A B le_rfl (by omega) hB
  have hA := eq_C_of_natDegree_eq_zero hd
  have hn : A.coeff 0 ≠ 0 := by
    intro hz
    exact ha (hA.trans (by rw [hz,map_zero]))
  exact Polynomial.isUnit_iff.mpr ⟨_,isUnit_iff_ne_zero.mpr hn,hA.symm⟩

theorem transform (h : SquarefreeForm F n) (M : Mobius) :
    SquarefreeForm (M.transform n F) n := by
  have he := M.adj_transform h.upper
  have hs : IsUnit (C ((M.a*M.d-M.b*M.c)^n)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ M.nonsingular))
  refine ⟨?_,M.degree_transform h.upper,?_⟩
  · intro hz
    rw [hz] at he
    have hne := mul_ne_zero hs.ne_zero h.nonzero
    rw [← he] at hne
    simp [Mobius.transform] at hne
  intro k A B ha hb hp
  let w := ((M.a*M.d-M.b*M.c)^n)⁻¹
  refine h.reduced k (M.adj.transform k A) (C w * M.adj.transform (n-2*k) B)
    (M.adj.degree_transform ha) ?_ ?_
  · have hl := (natDegree_C_mul_le w _).trans
      (M.adj.degree_transform (show B.natDegree ≤ n-2*k by omega))
    omega
  · rw [hp, M.adj.transform_square A B k n ha hb] at he
    calc
      F = C w * (C ((M.a*M.d-M.b*M.c)^n) * F) := by
        unfold w
        rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ M.nonsingular),map_one,one_mul]
      _ = _ := by rw [← he]; ring

end SquarefreeForm

namespace Mobius

open BeyondBox.TwistKummer

variable (M : Mobius) {g h : ℕ}

theorem regular (F : BinaryForm g) : SquarefreeForm (affine F) (2*g+2) := by
  have hd : (affine F).natDegree = F.poly.natDegree :=
    natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ)
      from Int.cast_injective) _
  refine SquarefreeForm.make (F := affine F) F.reduced ?_ ?_ <;>
    rw [hd] <;> rcases F.degree with he|he <;> omega

theorem pull_transform (F : BinaryForm g) :
    M.pull F = M.transform (2*g+2) (affine F) := by
  apply M.ext_regular
  intro x y hxy
  rw [M.eval_pull F hxy, M.eval_transform (regular F).upper hxy]

theorem regular_pull (F : BinaryForm g) : SquarefreeForm (M.pull F) (2*g+2) := by
  rw [M.pull_transform]
  exact (regular F).transform M

/-- A rational lift of the graph forces the same binary weight and a
single nonzero rational square as proportionality factor. -/
theorem equivalence (F : BinaryForm g) (G : BinaryForm h)
    (u v : ℚ[X]) (hv : v ≠ 0) (he : u^2 = affine F * M.pull G * v^2) :
    M.Equivalent F G := by
  have h' := M.regular_pull G
  have hu := h'.upper
  have hl := h'.lower
  exact (M.graph F G h'.squarefree (by omega) u v hv he).good

end Mobius
end BeyondBox.TwistRank
