module

public import BeyondBox.SquareAlgebra.Lift
public import BeyondBox.WeightedDiagonal.Cells
public import Mathlib.Tactic.ComputeDegree

/-!
# Counting the forbidden residue classes over the rationals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Icosahedron SquareAlgebra Polynomial

namespace Rational

variable {p : ℕ} [Fact p.Prime]

theorem lift_fibre (z : ZMod p) :
    #{x : ZMod (p^2) | reduce p x = z} ≤ p := by
  let f := fun t : ZMod p => (z.val : ZMod (p^2)) + step p t
  have hs : ({x : ZMod (p^2) | reduce p x = z} : Finset _) ⊆ univ.image f := by
    intro x hx
    obtain ⟨t,ht⟩ := exists_add_step ((mem_filter.mp hx).2.trans (reduce_val z).symm)
    exact mem_image.mpr ⟨t,mem_univ _,ht⟩
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_univ,ZMod.card]))

theorem lift_subset (S : Finset (ZMod (p^2))) (T : Finset (ZMod p))
    (h : ∀ x ∈ S, reduce p x ∈ T) : S.card ≤ p * T.card := by
  refine card_le_mul_card_image_of_maps_to (f := reduce p) h p fun y _ => ?_
  exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (lift_fibre y)

theorem roots_quadratic (d c : ZMod p) :
    #{u : ZMod p | u^2 + 15*u*d + c*d^2 = 0} ≤ 2 := by
  let f := X^2 + C (15*d) * X + C (c*d^2)
  have hd : f.natDegree = 2 := by unfold f; compute_degree!
  have hn : f ≠ 0 := by intro h; simp [h] at hd
  refine (card_le_degree_of_subset_roots (p := f) ?_).trans hd.le
  intro u hu
  rw [mem_roots hn, IsRoot]
  simp only [f,eval_add,eval_pow,eval_X,eval_mul,eval_C]
  rw [show 15*d*u = 15*u*d by ring]
  exact (mem_filter.mp hu).2

theorem roots_binary (d : ZMod p) : #{u : ZMod p | J d u = 0} ≤ 4 := by
  let S := fun c : ZMod p => univ.filter fun u => u^2 + 15*u*d + c*d^2 = 0
  have h : ({u : ZMod p | J d u = 0} : Finset _) ⊆ S 25 ∪ S 57 := by
    intro u hu
    simpa [S,J,mul_eq_zero] using hu
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (roots_quadratic d 25) (roots_quadratic d 57)))

abbrev BaseCell (p : ℕ) := ZMod (p^2) × ZMod (p^2)
abbrev TripleCell (p : ℕ) := BaseCell p × ZMod (p^2)

def rare (p : ℕ) [Fact p.Prime] : Finset (BaseCell p) :=
  univ.filter fun b => reduce p (b.1 * J b.1 b.2) = 0

theorem rare_bound (p : ℕ) [Fact p.Prime] :
    (rare p).card * p ≤ 5 * (univ : Finset (BaseCell p)).card := by
  let Z := univ.filter fun d => reduce p d = 0
  let U (d : ZMod (p^2)) := univ.filter fun u => J (reduce p d) (reduce p u) = 0
  have hu (d) : (U d).card ≤ p*4 := by
    refine (lift_subset (U d) {u | J (reduce p d) u = 0} ?_).trans
      (Nat.mul_le_mul_left _ (roots_binary _))
    exact fun u h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have hsub : rare p ⊆ Z ×ˢ univ ∪
      (univ : Finset (ZMod (p^2))).biUnion (fun d => ({d} : Finset _) ×ˢ U d) := by
    rintro ⟨d,u⟩ h
    have hh := (mem_filter.mp h).2
    rw [map_mul,reduce_J,mul_eq_zero] at hh
    rcases hh with hl | hr
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,mem_univ _⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_univ _,mem_product.mpr
        ⟨mem_singleton_self _,mem_filter.mpr ⟨mem_univ _,hr⟩⟩⟩)
  have hv : (rare p).card ≤ p * p^2 + p^2 * (p*4) := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · rw [card_product,card_univ,ZMod.card]
      exact Nat.mul_le_mul_right _ (lift_fibre 0)
    · refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _ : ZMod (p^2), p*4 := sum_le_sum fun d _ => by
          rw [card_product,card_singleton,one_mul]
          exact hu d
        _ = _ := by rw [sum_const,card_univ,ZMod.card,smul_eq_mul]
  rw [card_univ,Fintype.card_prod,ZMod.card]
  exact (Nat.mul_le_mul_right _ hv).trans_eq (by ring)

def forbidden (p : ℕ) [Fact p.Prime] : Finset (TripleCell p) :=
  univ.filter fun t => R t.1.1 t.1.2 t.2 = 0 ∨
    (t.1 ∈ rare p ∧ reduce p (R t.1.1 t.1.2 t.2) = 0)

theorem forbidden_fibre (hp : 5 ≤ p) (b : BaseCell p) :
    ((forbidden p).filter fun x => x.1 = b).card ≤
      3 + if b ∈ rare p then 3*p else 0 := by
  let T := (forbidden p).filter fun x => x.1 = b
  let S := T.image Prod.snd
  have hc : T.card = S.card := by
    symm
    exact card_image_of_injOn fun _ hx _ hy h =>
      Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h
  have hs : ∀ v ∈ S, R b.1 b.2 v = 0 ∨ (b ∈ rare p ∧ reduce p (R b.1 b.2 v) = 0) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rw [← (mem_filter.mp hx).2]
    exact (mem_filter.mp (mem_filter.mp hx).1).2
  rw [show ((forbidden p).filter fun x => x.1 = b).card = S.card from hc]
  split_ifs with h
  · let V : Finset (ZMod p) := {v : ZMod p | R (reduce p b.1) (reduce p b.2) v = 0}
    have hv : V.card ≤ 3 := roots_card_field _ _ (three_ne_zero hp) _
      (fun _ hv => (mem_filter.mp hv).2)
    have hi : ∀ v ∈ S, reduce p v ∈ V := by
      intro v hv'
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [← reduce_R]
      exact (hs v hv').elim (fun he => by rw [he,map_zero]) And.right
    exact (lift_subset S V hi).trans ((Nat.mul_le_mul_left p hv).trans (by omega))
  · have hr : reduce p (b.1 * J b.1 b.2) ≠ 0 :=
      fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩)
    rw [add_zero]
    refine le_trans (card_le_card ?_) (roots_card hp b.1 b.2 hr)
    exact fun v hv => mem_filter.mpr ⟨mem_univ _,(hs v hv).resolve_right (fun h' => h h'.1)⟩

theorem all_card (p : ℕ) [Fact p.Prime] :
    (univ : Finset (TripleCell p)).card = (univ : Finset (BaseCell p)).card * p^2 := by
  simp [TripleCell,ZMod.card]

theorem local_proper (hp : 5 ≤ p) :
    (forbidden p).card < (univ : Finset (TripleCell p)).card := by
  obtain ⟨v,hv⟩ := exists_branch_unit hp 1 1
  let t : TripleCell p := ((1,1),v.val)
  have ht : reduce p (R t.1.1 t.1.2 t.2) ≠ 0 := by simpa only [t,reduce_R,map_one,reduce_val] using hv
  have hnot : t ∉ forbidden p := by
    intro h
    exact ht ((mem_filter.mp h).2.elim (fun h' => by rw [h',map_zero]) And.right)
  exact card_lt_card ⟨subset_univ _,fun h => hnot (h (mem_univ _))⟩

end Rational

end BeyondBox.WeightedDiagonal
