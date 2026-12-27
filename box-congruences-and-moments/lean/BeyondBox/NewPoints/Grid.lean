module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Data.ZMod.Basic

/-!
# Interpolation in the moving supports and the lifted hyperplane coefficients
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.NewPoints

/-- An injective restriction on each site is also injective on the entire product.
The same finite set can be used at all sites and repetitions are allowed. -/
theorem tuple_vanishing {P ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Finset P) (Y : Set P) (degree : (P → ℚ) → Prop)
    (hspan : ∀ f : P → ℚ, degree f → (∀ x ∈ A, f x = 0) → ∀ x ∈ Y, f x = 0)
    (F : (ι → P) → ℚ)
    (hsite : ∀ x j, degree (fun z => F (Function.update x j z)))
    (hz : ∀ x, (∀ j, x j ∈ A) → F x = 0) :
    ∀ x, (∀ j, x j ∈ Y) → F x = 0 := by
  suffices ∀ I : Finset ι, ∀ x : ι → P,
      (∀ j ∈ I, x j ∈ Y) → (∀ j ∉ I, x j ∈ A) → F x = 0 by
    exact fun x hx => this univ x (fun j _ => hx j) (by simp)
  intro I
  induction I using Finset.induction_on with
  | empty => exact fun x _ hx => hz x fun j => hx j (notMem_empty _)
  | @insert i I hi ih =>
    intro x hx ha
    have hzero : ∀ z ∈ A, F (Function.update x i z) = 0 := by
      intro z hz
      apply ih
      · intro j hj
        have hji : j ≠ i := fun he => hi (he ▸ hj)
        rw [Function.update_of_ne hji]
        exact hx j (mem_insert_of_mem hj)
      · intro j hj
        by_cases hji : j = i
        · simpa [hji] using hz
        rw [Function.update_of_ne hji]
        exact ha j (by simp [hji, hj])
    simpa using hspan _ (hsite x i) hzero (x i) (hx i (mem_insert_self _ _))

/-- Lift a nonzero residue equation to a small integral equation avoiding a
nonzero polynomial of total degree at most D in the dual coordinates. -/
theorem lift_grid {ι : Type} [Finite ι] {p D : ℕ}
    (hp : p.Prime) (w : ι → ZMod p) (hne : w ≠ 0)
    (f : MvPolynomial ι ℚ) (hf : f.totalDegree ≤ D) (h : f ≠ 0) :
    ∃ w' : ι → ℕ, (∀ i, (w' i : ZMod p) = w i) ∧ (∀ i, w' i ≤ p * (D + 1)) ∧
      w' ≠ 0 ∧ MvPolynomial.eval (fun i => (w' i : ℚ)) f ≠ 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let lift (i : ι) (j : ℕ) := (w i).val + p * j
  let g (i : ι) (j : ℕ) := (lift i j : ℚ)
  have inj (i : ι) : Function.Injective (g i) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel (Nat.cast_injective hab))
  by_contra hno
  apply h
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset f
    (fun i => (range (D+1)).image (g i))
  · intro i
    rw [card_image_of_injective _ (inj i), card_range]
    exact Nat.lt_succ_of_le ((f.degreeOf_le_totalDegree i).trans hf)
  intro x hx
  choose j hj he using fun i => mem_image.mp (hx i)
  let w' (i : ι) := lift i (j i)
  have hw (i : ι) : (w' i : ZMod p) = w i := by
    simp [w', lift]
  have hb (i : ι) : w' i ≤ p * (D + 1) := by
    rw [Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (w i).val_lt.le (Nat.mul_le_mul_left p
      (Nat.le_of_lt_succ (mem_range.mp (hj i))))
  have hn : w' ≠ 0 := by
    intro e
    apply hne
    funext i
    rw [← hw i, e]
    simp
  by_contra hneval
  apply hno
  refine ⟨w', hw, hb, hn, ?_⟩
  have ex : (fun i => (w' i : ℚ)) = x := funext he
  rwa [ex]

/-- Simultaneous avoidance of an exceptional closed set on the product.
No uniform bound on the degree of its equation as the length varies is needed. -/
theorem lift_tuple {P : Type} {s N p D : ℕ} (hp : p.Prime)
    (w : Fin (N+1) → ZMod p) (hne : w ≠ 0) (A' : Finset P)
    (fibre : Set P) (degree : (P → ℚ) → Prop)
    (hspan : ∀ f : P → ℚ, degree f → (∀ x ∈ A', f x = 0) → ∀ x ∈ fibre, f x = 0)
    (Φ : (Fin s → P) → (Fin (N+1) → ℕ) → ℚ)
    (hsite : ∀ x j w, degree (fun z => Φ (Function.update x j z) w))
    (hw : ∀ x, ∃ f : MvPolynomial (Fin (N+1)) ℚ, f.totalDegree ≤ D ∧
      ∀ w, Φ x w = MvPolynomial.eval (fun i => (w i : ℚ)) f)
    (hΦ : ∃ x w, (∀ j, x j ∈ fibre) ∧ Φ x w ≠ 0) :
    ∃ x, ∃ w' : Fin (N+1) → ℕ, (∀ j, x j ∈ A') ∧ (∀ i, (w' i : ZMod p) = w i) ∧
      (∀ i, w' i ≤ p * (D + 1)) ∧ w' ≠ 0 ∧ Φ x w' ≠ 0 := by
  obtain ⟨x, v, hx, hv⟩ := hΦ
  have ha : ∃ y, (∀ j, y j ∈ A') ∧ Φ y v ≠ 0 := by
    by_contra! hall
    exact hv (tuple_vanishing A' fibre degree hspan (fun z => Φ z v)
      (fun z j => hsite z j v) hall x hx)
  obtain ⟨y, hy, h⟩ := ha
  obtain ⟨f, hf, he⟩ := hw y
  have fn : f ≠ 0 := by
    intro e
    exact h (by simp [he, e])
  obtain ⟨w', hmod, hb, hn, hval⟩ := lift_grid hp w hne f hf fn
  exact ⟨y, w', hy, hmod, hb, hn, by rwa [he]⟩

end BeyondBox.NewPoints
