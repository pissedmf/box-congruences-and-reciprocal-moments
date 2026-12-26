module

public import BeyondBox.Grid.Weighted

/-!
# Small integer points avoiding finitely many bad projections
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.Grid

variable {α ι R : Type*} [Fintype α] {n : ℕ} [CommRing R] [IsDomain R]

omit [CommRing R] [IsDomain R] in
theorem mass_one {u : α → R} (hu : Function.Injective u) : Mass u 1 := by
  intro y
  have h : (univ.filter (fun x => u x = y)).card ≤ 1 :=
    card_le_one.mpr fun _ hx _ hz =>
      hu ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  exact_mod_cast h

theorem avoids {u : α → R} (hu : Function.Injective u)
    {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (hs : f.totalDegree < Fintype.card α) :
    ∃ x : Fin n → α, eval (u ∘ x) f ≠ 0 := by
  by_contra! h
  have hb := weighted (by norm_num) (mass_one hu) hf univ (fun x _ => h x)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_one,mul_comm] at hb
  have hp : 0 < Fintype.card α := (Nat.zero_le _).trans_lt hs
  exact hs.not_ge (Nat.cast_le.mp (le_of_mul_le_mul_right hb (by positivity)))

omit [IsDomain R] in
theorem product_degree (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

theorem avoid_all [CharZero R] {H : ℕ} (s : Finset ι) (f : ι → MvPolynomial (Fin n) R)
    (hf : ∀ i ∈ s, f i ≠ 0) (hs : ∑ i ∈ s, (f i).totalDegree < H) :
    ∃ x : Fin n → Fin H, ∀ i ∈ s, eval (fun j => ((x j).val : R)) (f i) ≠ 0 := by
  let u (x : Fin H) := (x.val : R)
  have hu : Function.Injective u := fun _ _ h => Fin.ext (Nat.cast_injective (R := R) h)
  obtain ⟨x,hx⟩ := avoids hu (prod_ne_zero_iff.mpr hf)
    ((product_degree s f).trans_lt (by rwa [Fintype.card_fin]))
  rw [map_prod,prod_ne_zero_iff] at hx
  exact ⟨x,hx⟩

end BeyondBox.Grid
