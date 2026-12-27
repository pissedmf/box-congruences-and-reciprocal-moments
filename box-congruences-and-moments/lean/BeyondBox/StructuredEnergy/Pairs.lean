module

public import BeyondBox.StructuredEnergy.RootChoice

/-!
# Counting pairs of polynomial parameters by differences
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {K : Type*} [Field K] [DecidableEq K] {d : ℕ}
  {S B V : Finset K} {P Q : K[X]} {t : K} {R : ℝ}

def parameterPairs (S : Finset K) (Q : K[X]) (t : K) :=
  (S ×ˢ S).filter fun w => Q.eval w.1 - Q.eval w.2 = t

def pairImage (S : Finset K) (P Q : K[X]) (t : K) :=
  (parameterPairs S Q t).image fun w => (P.eval w.1, P.eval w.2)

theorem all_differences (S : Finset K) (hQ : 0 < Q.natDegree) (hd : Q.natDegree ≤ d)
    (t : K) : (parameterPairs S Q t).card ≤ d * S.card := by
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst)
  · exact fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1
  · intro u _
    apply le_trans _ ((polynomial_fibre hQ S (Q.eval u - t)).trans hd)
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro w hw
      obtain ⟨hw,he⟩ := mem_filter.mp hw
      obtain ⟨hw,hv⟩ := mem_filter.mp hw
      exact mem_fibre.mpr ⟨(mem_product.mp hw).2, by rw [← he, ← hv]; ring⟩
    · intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

theorem image_differences (hP : 0 < P.natDegree) (hd : P.natDegree ≤ d)
    (h : ((pairImage S P Q t).card : ℝ) ≤ R) :
    ((parameterPairs S Q t).card : ℝ) ≤ (d:ℝ)^2 * R := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  suffices (parameterPairs S Q t).card ≤ d ^ 2 * (pairImage S P Q t).card by
    exact_mod_cast this
  unfold pairImage
  apply card_le_mul_card_image
  intro x _
  have hs : ((parameterPairs S Q t).filter fun w => (P.eval w.1,P.eval w.2) = x) ⊆
      fibre S (fun u => P.eval u) x.1 ×ˢ fibre S (fun u => P.eval u) x.2 := by
    intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hw).1
    exact mem_product.mpr ⟨mem_fibre.mpr ⟨h₁,congrArg Prod.fst he⟩,
      mem_fibre.mpr ⟨h₂,congrArg Prod.snd he⟩⟩
  apply (card_le_card hs).trans
  rw [card_product,sq]
  exact Nat.mul_le_mul ((polynomial_fibre hP _ _).trans hd)
    ((polynomial_fibre hP _ _).trans hd)

theorem parameter_count (hP : 0 < P.natDegree) (hk : P.natDegree ≤ Q.natDegree)
    (hd : Q.natDegree ≤ d) (hV : V.card ≤ d^2) (hR : 0 ≤ R)
    (hm : ∀ x ∈ S, Q.eval x ∈ B)
    (hi : ∀ t ∉ V, ((pairImage S P Q t).card : ℝ) ≤ R) :
    (S.card : ℝ)^2 ≤ (d:ℝ)^3*S.card + (B-B).card * ((d:ℝ)^2 * R) := by
  have hc : S.card ^ 2 = ∑ t ∈ B-B, (parameterPairs S Q t).card := by
    rw [sq, ← card_product]
    exact card_eq_sum_card_fiberwise (f := fun w => Q.eval w.1 - Q.eval w.2)
      fun x hx => sub_mem_sub (hm _ (mem_product.mp hx).1) (hm _ (mem_product.mp hx).2)
  have hs : ∀ t ∈ B-B, ((parameterPairs S Q t).card : ℝ) ≤
      (if t ∈ V then (d:ℝ)*S.card else 0) + (d:ℝ)^2 * R := by
    intro t _
    split
    · exact (show ((parameterPairs S Q t).card : ℝ) ≤ (d:ℝ)*S.card by
        exact_mod_cast all_differences S (hP.trans_le hk) hd t).trans
          (le_add_of_nonneg_right (by positivity))
    · rename_i h
      rw [zero_add]
      exact image_differences hP (hk.trans hd) (hi _ h)
  have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
  push_cast at hc'
  rw [hc']
  apply (sum_le_sum hs).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have he : (((B-B).filter (· ∈ V)).card:ℝ) ≤ (d:ℝ)^2 := by
    exact_mod_cast (card_le_card (show (B-B).filter (· ∈ V) ⊆ V from
      fun _ hw => (mem_filter.mp hw).2)).trans hV
  exact add_le_add ((mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by ring)) le_rfl

end BeyondBox.StructuredEnergy
