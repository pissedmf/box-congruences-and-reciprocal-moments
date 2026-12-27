module

public import BeyondBox.MomentGeometry.Hierarchy
public import BeyondBox.MomentGeometry.Counts
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Bounding every omitted coordinate independently
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.MomentGeometry

variable {ι A L : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Field L]
  {t a b : ℕ} {k : Fin t → ℕ} {P : MvPolynomial ι L} {I : Finset ι}

/-- A tuple in a maximal class passes its own test and fails all
one-coordinate enlargements. -/
def MaximalAt (P : MvPolynomial ι L) (x : ι → L) (I : Finset ι) : Prop :=
  eval x (test P I) ≠ 0 ∧ ∀ j ∈ Iᶜ, eval x (test P (insert j I)) = 0

theorem pick_maximal [Infinite L] (h : ∀ S, Valid k a b S (test P S)) (x : ι → L) :
    ∃ I, MaximalAt P x I := by
  let T := univ.filter fun S => eval x (test P S) ≠ 0
  obtain ⟨y,hy⟩ := witness (h ∅).ne
  have hx : (∅ : Finset ι) ∈ T :=
    mem_filter.mpr ⟨mem_univ _, by rwa [(h ∅).depends x y (by simp)]⟩
  obtain ⟨S,hS,hs⟩ := exists_max_image T card ⟨_,hx⟩
  refine ⟨S,(mem_filter.mp hS).2,fun j hj => ?_⟩
  by_contra hn
  have hle := hs (insert j S) (mem_filter.mpr ⟨mem_univ _,hn⟩)
  rw [card_insert_of_notMem (mem_compl.mp hj)] at hle
  omega

omit [Fintype A] in
/-- Fixing retained coordinates, specialize the next test to a nonzero
polynomial in one omitted coordinate. -/
theorem coordinate_bound (h : ∀ S, Valid k a b S (test P S))
    {u : A → L} (hu : Function.Injective u) (E : Finset (ι → A))
    (hm : ∀ x ∈ E, MaximalAt P (u ∘ x) I)
    (he : ∀ x ∈ E, ∀ y ∈ E, ∀ i ∈ I, x i = y i)
    (j : ι) (hj : j ∈ Iᶜ) :
    (E.image (fun x => x j)).card ≤ b * (Fintype.card ι + 1) ^ Fintype.card ι := by
  rcases eq_empty_or_nonempty E with rfl|⟨x,hx⟩
  · simp
  let S := insert j I
  let q := along (test P S) (u ∘ x) j
  obtain ⟨z,hz⟩ := extension (hm x hx).1 hj
  have hq : q ≠ 0 := by
    intro hq
    apply hz
    rw [← line_eval]
    change q.eval z = 0
    rw [hq,Polynomial.eval_zero]
  let T := E.image (fun x => x j)
  have hr : T.image u ⊆ q.roots.toFinset := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr ?_)
    change (along (test P S) (u ∘ x) j).eval (u (w j)) = 0
    rw [line_eval]
    refine ((h S).depends _ (u ∘ w) ?_).trans ((hm _ hw).2 _ hj)
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simp
    have ne : i ≠ j := fun e => mem_compl.mp hj (e ▸ hi)
    rw [Function.update_of_ne ne]
    exact congrArg u (he _ hx _ hw _ hi)
  have hd := ((line_degree _ (u ∘ x) j).trans (h S).degree).trans
    (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega) (card_le_univ Sᶜ)))
  change T.card ≤ _
  rw [← card_image_of_injective T hu]
  exact (card_le_card hr).trans (q.roots.toFinset_card_le.trans
    (q.card_roots'.trans (show q.natDegree ≤ _ from hd)))

omit [Fintype A] in
/-- The two restrictions to I and its complement determine the tuple. -/
theorem joint_injective {x y : ι → A}
    (hi : ∀ i ∈ I, x i = y i) (hj : ∀ j ∈ Iᶜ, x j = y j) : x = y := by
  funext i
  by_cases h : i ∈ I
  · exact hi _ h
  exact hj _ (mem_compl.mpr h)

def capacity (b n : ℕ) : ℕ := (b * (n+1)^n + 1)^n

omit [Fintype A] in
theorem completion_bound (h : ∀ S, Valid k a b S (test P S))
    {u : A → L} (hu : Function.Injective u) (E : Finset (ι → A))
    (hm : ∀ x ∈ E, MaximalAt P (u ∘ x) I)
    (he : ∀ x ∈ E, ∀ y ∈ E, ∀ i ∈ I, x i = y i) :
    E.card ≤ capacity b (Fintype.card ι) := by
  let n := Fintype.card ι
  let B := b * (n+1)^n + 1
  let T := fun j : ↥(Iᶜ) => E.image fun x => x j
  have hi : E.card ≤ (Fintype.piFinset T).card := by
    refine card_le_card_of_injOn (fun (x : ι → A) (j : ↥(Iᶜ)) => x j)
      (fun x hx => Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hx) ?_
    exact fun x hx y hy hxy => joint_injective (he x hx y hy)
      fun j hj => congrFun hxy ⟨j,hj⟩
  rw [Fintype.card_piFinset] at hi
  refine hi.trans ((prod_le_prod (g := fun _ => B) fun j _ => ?_).trans ?_)
  · exact (coordinate_bound h hu E hm he j j.property).trans (Nat.le_succ _)
  rw [prod_const,card_univ,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by unfold B; omega) (card_le_univ _)

end BeyondBox.MomentGeometry
