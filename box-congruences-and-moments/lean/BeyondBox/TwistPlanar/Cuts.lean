module

public import BeyondBox.TwistFrames.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary crossings on horizontal and vertical lines
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.TwistAsymptotic BeyondBox.TwistFrames Polynomial
open scoped Classical

namespace BeyondBox.TwistPlanar

/-- The actual quartic shell in the square of radius `U / η`. -/
def win (A B : ℤ) (η U : ℝ) : Set (ℝ × ℝ) :=
  {p | (η^2 * U^4 < realQ A B p ∧ realQ A B p ≤ U^4) ∧
    |p.1| ≤ U / η ∧ |p.2| ≤ U / η}

/-- At most `n` marked points suffice to witness every change of membership. -/
def Cuts (P : ℝ → Prop) (n : ℕ) : Prop :=
  ∃ C : Finset ℝ, C.card ≤ n ∧
    ∀ x y : ℝ, x ≤ y → (¬ (P x ↔ P y)) → ∃ c ∈ C, x ≤ c ∧ c ≤ y

private theorem Cuts.and {P Q : ℝ → Prop} {m n : ℕ} (hp : Cuts P m) (hq : Cuts Q n) :
    Cuts (fun x => P x ∧ Q x) (m+n) := by
  obtain ⟨s,hs,h⟩ := hp
  obtain ⟨t,ht,k⟩ := hq
  refine ⟨s ∪ t, (card_union_le _ _).trans (Nat.add_le_add hs ht), ?_⟩
  intro x y hxy hne
  by_cases he : P x ↔ P y
  · obtain ⟨z,hz,hz'⟩ := k x y hxy (fun hf => hne (and_congr he hf))
    exact ⟨z, mem_union_right _ hz, hz'⟩
  obtain ⟨z,hz,hz'⟩ := h x y hxy he
  exact ⟨z, mem_union_left _ hz, hz'⟩

private theorem cuts_const (P : Prop) : Cuts (fun _ => P) 0 :=
  ⟨∅, le_rfl, fun _ _ _ h => False.elim (h Iff.rfl)⟩

private theorem cuts_abs (R : ℝ) : Cuts (fun x => |x| ≤ R) 2 := by
  refine ⟨{-R,R}, (card_insert_le _ _).trans (by simp), ?_⟩
  intro x y hxy hne
  simp only [abs_le] at hne
  by_cases hx : x < -R
  · have hy : -R ≤ y := by
      by_contra! hy
      exact hne (iff_of_false (fun h => hx.not_ge h.1) (fun h => hy.not_ge h.1))
    exact ⟨-R, by simp, hx.le, hy⟩
  have hx' := le_of_not_gt hx
  have hy' := hx'.trans hxy
  have hxr : x ≤ R := by
    by_contra! h
    exact hne (iff_of_false (fun k => h.not_ge k.2)
      (fun k => h.not_ge (hxy.trans k.2)))
  exact ⟨R, by simp, hxr, le_of_not_gt fun h =>
    hne (iff_of_true ⟨hx',hxr⟩ ⟨hy',h.le⟩)⟩

private theorem cuts_level (p : ℝ[X]) (hp : p.natDegree ≤ 4) (c : ℝ) :
    Cuts (fun x => c < p.eval x) 4 := by
  refine ⟨(p - C c).roots.toFinset, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le _ _).trans (max_le hp (by simp))))
  intro x y hxy hne
  have hz : p - C c ≠ 0 := by
    intro he
    simp only [sub_eq_zero.mp he, eval_C, iff_self, not_true_eq_false] at hne
  have hi : c ∈ (fun z => p.eval z) '' Set.Icc x y := by
    by_cases hx : c < p.eval x
    · have hy : p.eval y ≤ c := le_of_not_gt fun hy => hne (iff_of_true hx hy)
      exact intermediate_value_Icc' hxy p.continuousOn ⟨hy, hx.le⟩
    have hy : c < p.eval y := by
      by_contra hy
      exact hne (iff_of_false hx hy)
    exact intermediate_value_Icc hxy p.continuousOn ⟨le_of_not_gt hx, hy.le⟩
  obtain ⟨z,hz',he⟩ := hi
  refine ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hz).mpr ?_), hz'⟩
  change (p - C c).eval z = 0
  rw [eval_sub, eval_C, sub_eq_zero]
  exact he

private theorem cuts_range (p : ℝ[X]) (hp : p.natDegree ≤ 4) (c d : ℝ) :
    Cuts (fun x => c < p.eval x ∧ p.eval x ≤ d) 8 := by
  refine Cuts.and (Q := fun x => p.eval x ≤ d) (n := 4) (cuts_level p hp c) ?_
  obtain ⟨s,hs,h⟩ := cuts_level p hp d
  refine ⟨s,hs,?_⟩
  intro x y hxy hne
  exact h x y hxy fun he => hne (by simpa only [not_lt] using not_congr he)

private def polyQ (A B : ℤ) (p q : ℝ[X]) : ℝ[X] :=
  q * (p^3 + C (A:ℝ) * p * q^2 + C (B:ℝ) * q^3)

private theorem degree_bound (A B : ℤ) {p q : ℝ[X]}
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) : (polyQ A B p q).natDegree ≤ 4 :=
  natDegree_mul_le_of_le hq (natDegree_add_le_of_le
    (natDegree_add_le_of_le (natDegree_pow_le_of_le 3 hp)
      (natDegree_mul_le_of_le
        (natDegree_mul_le_of_le (natDegree_C (A:ℝ)).le hp)
        (natDegree_pow_le_of_le 2 hq)))
    (natDegree_mul_le_of_le (natDegree_C (B:ℝ)).le (natDegree_pow_le_of_le 3 hq)))

theorem horizontal_cuts (A B : ℤ) (η U b : ℝ) :
    Cuts (fun x => (x,b) ∈ win A B η U) 10 := by
  have h := cuts_range _ (degree_bound A B natDegree_X_le
    (show (C b).natDegree ≤ 1 by simp)) (η^2 * U^4) (U^4)
  simpa only [win, Set.mem_ofPred_eq, polyQ, realQ, realG, eval_mul, eval_pow, eval_C,
    eval_X, eval_add] using h.and ((cuts_abs (U/η)).and (cuts_const (|b| ≤ U/η)))

theorem vertical_cuts (A B : ℤ) (η U a : ℝ) :
    Cuts (fun y => (a,y) ∈ win A B η U) 10 := by
  have h := cuts_range _ (degree_bound A B (show (C a).natDegree ≤ 1 by simp)
    natDegree_X_le) (η^2 * U^4) (U^4)
  simpa only [win, Set.mem_ofPred_eq, polyQ, realQ, realG, eval_mul, eval_pow, eval_C,
    eval_X, eval_add] using h.and ((cuts_const (|a| ≤ U/η)).and (cuts_abs (U/η)))

end BeyondBox.TwistPlanar
