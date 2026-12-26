module

public import BeyondBox.Grid.Projection

/-!
# A grid estimate from equations on coordinate projections

Long fibres lower the dimension parameter by one. The short
fibres contribute at most the degree bound per tail.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.Grid

variable {F : Type*} [Field F] {n h b N : ℕ}
  {S : Finset (Fin (n+1) → F)}

omit [Field F] in
theorem width_tail (hw : Width S N) {T : Finset (Fin n → F)} (ht : T ⊆ tails S) :
    Width T N := by
  intro i
  refine (card_le_card ?_).trans (hw i.succ)
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (ht hz)
  exact mem_image.mpr ⟨x,hx,rfl⟩

omit [Field F] in
theorem split_fibres (hw : Width S N) (b : ℕ) :
    S.card ≤ (tails S).card * b + (long S b).card * N := by
  let w := fun z => (S.filter fun x => Fin.tail x = z).card
  have he : S.card = ∑ z ∈ tails S, w z :=
    card_eq_sum_card_fiberwise (f := Fin.tail) (fun x hx => mem_image_of_mem _ hx)
  rw [he,show long S b = (tails S).filter (fun z => b < w z) from rfl]
  have ht : ∑ z ∈ tails S, w z ≤ ∑ z ∈ tails S, (b + if b < w z then N else 0) := by
    refine sum_le_sum fun z _ => ?_
    split_ifs with h
    · have hl : w z ≤ N :=
        (card_le_card_of_injOn _ (fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1)
          (tail_inj S z)).trans (hw 0)
      omega
    omega
  simpa [sum_add_distrib,← sum_filter] using ht

theorem empty_of_relations {T : Finset (Fin n → F)} (hr : Relations T 0 b) :
    T = ∅ := by
  obtain ⟨P,hp,_,he⟩ := hr Fin.elim0
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := he x hx
  rw [P.eq_C_of_isEmpty] at h hp
  rw [eval_C] at h
  exact C_ne_zero.mp hp h

theorem dimension {T : Finset (Fin n → F)} (hw : Width T N) (hr : Relations T (h+1) b)
    (hn : 1 ≤ N) :
    T.card ≤ (b+1)^n * N^h := by
  induction n generalizing h with
  | zero =>
    have ht : T.card ≤ 1 := card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
    simpa using ht.trans (one_le_pow₀ (n := h) hn)
  | succ n ih =>
    have ha := ih (width_tail hw (Subset.refl _)) (relations_tail hr)
    have hb : (long T b).card * N ≤ (b+1)^n * N^h := by
      cases h with
      | zero => rw [empty_of_relations (relations_long hr),card_empty,zero_mul]; exact Nat.zero_le _
      | succ h =>
        rw [pow_succ N,← mul_assoc]
        exact Nat.mul_le_mul_right _ (ih (width_tail hw (filter_subset _ _)) (relations_long hr))
    apply (split_fibres hw b).trans
    refine (Nat.add_le_add (Nat.mul_le_mul_right b ha) hb).trans_eq ?_
    ring

end BeyondBox.Grid
