module

public import BeyondBox.Cut.Counting
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Schwartz–Zippel for repeated parameters, fibre estimates

We use Mathlib's equivalence peeling off one variable. The input set
consists of labelled sites and its value map need not be injective.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.Grid

variable {α R : Type*} [Fintype α] {n : ℕ} [CommRing R] [IsDomain R]
  {W : ℝ} {u : α → R}

/-- A uniform bound for the number of sites attaining any single value. -/
def Mass {α R : Type*} [Fintype α] (u : α → R) (W : ℝ) : Prop :=
  ∀ y : R, ((univ.filter (fun x => u x = y)).card : ℝ) ≤ W

omit [Fintype α] in
theorem tail_inj (s : Finset (Fin (n+1) → α)) (z : Fin n → α) :
    Set.InjOn (fun x : Fin (n+1) → α => x 0) (s.filter fun x => Fin.tail x = z) := by
  intro x hx y hy he
  have ht := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  exact (Fin.cons_self_tail x).symm.trans
    ((congrArg₂ (Fin.cons (α := fun _ : Fin (n+1) => α)) he ht).trans (Fin.cons_self_tail y))

theorem tail_bound (s : Finset (Fin (n+1) → α)) (t : Finset (Fin n → α))
    (hs : ∀ x ∈ s, Fin.tail x ∈ t) :
    (s.card : ℝ) ≤ (t.card : ℝ) * Fintype.card α := by
  refine count_by_targets _ Fin.tail _ hs (by positivity) fun z _ => Nat.cast_le.mpr ?_
  rw [← card_univ]
  exact card_le_card_of_injOn _ (fun _ _ => mem_univ _) (tail_inj s z)

theorem roots (hw : 0 ≤ W) (hm : Mass u W) (q : Polynomial R) (hq : q ≠ 0)
    (s : Finset α) (hs : ∀ x ∈ s, q.eval (u x) = 0) :
    (s.card : ℝ) ≤ q.natDegree * W := by
  have h : ∀ x ∈ s, u x ∈ q.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr (hs _ hx))
  refine (count_by_targets _ u _ h hw ?_).trans
    (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (q.roots.toFinset_card_le.trans q.card_roots')) hw)
  intro y _
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ _)))).trans (hm y)

theorem regular_fibre (hw : 0 ≤ W) (hm : Mass u W)
    (f : MvPolynomial (Fin (n+1)) R) (s : Finset (Fin (n+1) → α))
    (hs : ∀ x ∈ s, eval (u ∘ x) f = 0)
    (z : Fin n → α) (hz : eval (u ∘ z) (finSuccEquiv R n f).leadingCoeff ≠ 0) :
    ((s.filter fun x => Fin.tail x = z).card : ℝ) ≤ (finSuccEquiv R n f).natDegree * W := by
  let P := finSuccEquiv R n f
  let q := P.map (eval (u ∘ z))
  have hq : q ≠ 0 := by
    intro he
    apply hz
    change eval _ (P.coeff P.natDegree) = 0
    rw [← Polynomial.coeff_map, show P.map (eval (u ∘ z)) = 0 from he, Polynomial.coeff_zero]
  let t := s.filter fun x => Fin.tail x = z
  let J := t.image fun x => x 0
  have hJ : J.card = t.card := card_image_iff.mpr (tail_inj s z)
  have hr (x₀) (hx : x₀ ∈ J) : q.eval (u x₀) = 0 := by
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨hxs,he⟩ := mem_filter.mp hx'
    have hh : Fin.cons (u (x 0)) (u ∘ z) = u ∘ x := by
      subst z
      exact Fin.cons_self_tail (u ∘ x)
    rw [← eval_eq_eval_mv_eval', hh]
    exact hs x hxs
  change (t.card : ℝ) ≤ _
  rw [← hJ]
  exact (roots hw hm q hq J hr).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Polynomial.natDegree_map_le) hw)

end BeyondBox.Grid
