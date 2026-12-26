module

public import BeyondBox.Slicing.Expansion
public import BeyondBox.Grid.Avoid

/-!
# Selecting bounded integer coefficients

The obstruction polynomials may be defined over an extension.
Only the proposed coefficients are confined to the prime field.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.Slicing

variable {L κ ι γ : Type*} [Field L] [Fintype ι] [Fintype γ]
  {p b n : ℕ}

theorem select [CharP L p] (hp : b < p)
    (Q : MvPolynomial (Fin n) L) (hq : Q ≠ 0) (hd : Q.totalDegree ≤ b) :
    ∃ x : Fin n → Fin (b+1), eval (fun i => ((x i).val : L)) Q ≠ 0 := by
  let u (x : Fin (b+1)) := (x.val : L)
  have hu : Function.Injective u := by
    intro i j h
    have hh (x y : Fin (b+1)) (hxy : x.val ≤ y.val) (he : u x = u y) : x = y := by
      by_contra hn
      have hlt : x.val < y.val := lt_of_le_of_ne hxy (fun h => hn (Fin.ext h))
      have hd : (↑(y.val - x.val) : L) = 0 := by
        rw [Nat.cast_sub hxy,sub_eq_zero]
        exact he.symm
      exact Nat.not_dvd_of_pos_of_lt (by omega) (show y.val-x.val < p by omega)
        ((CharP.cast_eq_zero_iff L p _).mp hd)
    rcases le_total i.val j.val with h'|h'
    · exact hh i j h' h
    exact (hh j i h' h.symm).symm
  exact Grid.avoids hu hq (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le hd)

theorem avoid [CharP L p] (hp : b < p) (A : Finset κ)
    (Q : κ → MvPolynomial (Fin n) L) (hq : ∀ i ∈ A, Q i ≠ 0)
    (hd : ∑ i ∈ A, (Q i).totalDegree ≤ b) :
    ∃ x : Fin n → Fin (b+1), ∀ j ∈ A, eval (fun i => ((x i).val : L)) (Q j) ≠ 0 := by
  obtain ⟨x,hx⟩ := select hp _ (prod_ne_zero_iff.mpr hq) ((Grid.product_degree A Q).trans hd)
  rw [map_prod,prod_ne_zero_iff] at hx
  exact ⟨x,hx⟩

variable {F : Type*} [AddCommGroup F] [DecidableEq F]

def lin (u : ι → Fin (b+1)) (x : ι → F) := ∑ i, (u i).val • x i

theorem lin_mem (u : ι → Fin (b+1)) (x : ι → F) {A : Finset F} (hx : ∀ i, x i ∈ A) :
    lin u x ∈ alphabet (Fintype.card ι * b) A := by
  refine member _ ?_ hx
  simpa using (sum_le_sum (s := univ) (fun i _ =>
    show (u i).val ≤ b by omega))

theorem two_changes {a : ℕ} (u : γ → ι → Fin (a+1)) (v : γ → Fin (b+1))
    (x : ι → F) {A : Finset F} (hx : ∀ i, x i ∈ A) :
    lin v (fun j => lin (u j) x) ∈
      alphabet (Fintype.card γ * b) (alphabet (Fintype.card ι * a) A) :=
  lin_mem _ _ fun _ => lin_mem _ _ hx

end BeyondBox.Slicing
