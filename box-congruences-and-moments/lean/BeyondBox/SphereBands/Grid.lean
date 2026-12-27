module

public import BeyondBox.SphereBands.Tensor
public import Mathlib.Combinatorics.Nullstellensatz

/-!
# Eliminating all moving normal parameters by interpolation
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands

variable {ι κ : Type*} {d t D : ℕ}

def join (x : ι → ℂ) (w : κ → ℂ) : ι ⊕ κ → ℂ := Sum.elim x w

/-- All variables in a selected block may vary independently. -/
private theorem normal_section (P : MvPolynomial (ι ⊕ κ) ℂ) (x : ι → ℂ) :
    ∃ Q : MvPolynomial κ ℂ, Q.totalDegree ≤ P.totalDegree ∧
      ∀ w, eval w Q = eval (join x w) P := by
  let g : ι ⊕ κ → MvPolynomial κ ℂ := Sum.elim (fun i => C (x i)) X
  refine ⟨eval₂Hom C g P, degree_section P g (fun i => ?_), fun w => ?_⟩
  · cases i <;> simp [g]
  rw [eval_section]
  congr 2
  funext i
  cases i <;> simp [g, join]

private theorem tuple_section (P : MvPolynomial (ι ⊕ κ) ℂ) (w : κ → ℂ) :
    ∃ Q : MvPolynomial ι ℂ, Q.totalDegree ≤ P.totalDegree ∧
      ∀ x, eval x Q = eval (join x w) P := by
  let g : ι ⊕ κ → MvPolynomial ι ℂ := Sum.elim X (fun i => C (w i))
  refine ⟨eval₂Hom C g P, degree_section P g (fun i => ?_), fun x => ?_⟩
  · cases i <;> simp [g]
  rw [eval_section]
  congr 2
  funext i
  cases i <;> simp [g, join]

/-- The grid has D+1 consecutive integer choices in every coordinate. -/
def OnGrid (b : κ → ℤ) (D : ℕ) (w : κ → ℤ) : Prop :=
  ∀ i, ∃ n : ℕ, n ≤ D ∧ w i = b i + n

theorem grid_vanish [Finite κ] {P : MvPolynomial (ι ⊕ κ) ℂ} (hP : P.totalDegree ≤ D)
    {b : κ → ℤ} {x : ι → ℂ}
    (hvan : ∀ w, OnGrid b D w → eval (join x (fun i => (w i : ℂ))) P = 0)
    (w : κ → ℂ) : eval (join x w) P = 0 := by
  obtain ⟨Q, hd, he⟩ := normal_section P x
  let L := fun i => (range (D + 1)).image fun n : ℕ => ((b i + (n : ℤ) : ℤ) : ℂ)
  have hz : Q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset Q L
    · intro i
      have hinj : Function.Injective (fun n : ℕ => ((b i + (n : ℤ) : ℤ) : ℂ)) := by
        intro n m h
        change ((b i + (n : ℤ) : ℤ) : ℂ) = ((b i + (m : ℤ) : ℤ) : ℂ) at h
        simp only [Int.cast_add, Int.cast_natCast] at h
        exact_mod_cast add_left_cancel h
      rw [show (L i).card = D+1 by unfold L; rw [card_image_of_injective _ hinj, card_range]]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q i).trans (hd.trans hP))
    intro z hz
    choose n hn hzn using fun i => mem_image.mp (hz i)
    rw [he, ← show (fun i => ((b i + (n i : ℤ) : ℤ) : ℂ)) = z from funext hzn]
    exact hvan (fun i => b i + (n i : ℤ)) fun i =>
      ⟨n i, Nat.le_of_lt_succ (mem_range.mp (hn i)), rfl⟩
  rw [← he, hz, map_zero]

/-- Tensor descent with moving parameters. A single form on the product,
proper at a complex tuple, suffices. Neither a preferred normal nor a
rational point in the complement of the exceptional set is needed. -/
theorem grid_kernel [Finite κ] {P : MvPolynomial ((Fin t × Fin d) ⊕ κ) ℚ}
    (hP : P.totalDegree ≤ D) {b : κ → ℤ} {A : Finset (Fin d → ℤ)}
    {S : Set (Fin d → ℂ)} {x : Fin t → Fin d → ℂ} {w : κ → ℂ}
    (hx : ∀ i, x i ∈ S) (hn : aeval (join (Function.uncurry x) w) P ≠ 0)
    (hv : ∀ X : Fin t → Fin d → ℤ, (∀ i, X i ∈ A) → ∀ z, OnGrid b D z →
      aeval (join (fun p => (X p.1 p.2 : ℂ)) (fun i => (z i : ℂ))) P = 0) :
    HasEquation A S D := by
  let F := MvPolynomial.map (algebraMap ℚ ℂ) P
  have hF : F.totalDegree ≤ D :=
    (degree_complex P).trans hP
  obtain ⟨Q, hd, he⟩ := tuple_section F w
  apply complex_tensor_kernel (hd.trans hF)
  · refine ⟨x, hx, ?_⟩
    rw [he]
    unfold F
    rw [eval_complex]
    exact hn
  intro X hX
  rw [he]
  apply grid_vanish hF (b := b)
  intro z hz
  exact (eval_complex P _).trans (hv X hX z hz)

end BeyondBox.SphereBands
