module

public import BeyondBox.Grid.Fibres

/-!
# Polynomial relations on projections and the long fibres of a grid

If every h+1 coordinates satisfy a bounded relation, the tails
with more than b first coordinates satisfy relations on every h
coordinates. Each relation may use its own polynomial.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.Grid

variable {F : Type*} [Field F] {n h b N : ℕ}
  {S : Finset (Fin (n+1) → F)}

def Relations (S : Finset (Fin n → F)) (h b : ℕ) : Prop :=
  ∀ π : Fin h → Fin n, ∃ P : MvPolynomial (Fin h) F,
    P ≠ 0 ∧ P.totalDegree ≤ b ∧ ∀ x ∈ S, eval (x ∘ π) P = 0

def Width (S : Finset (Fin n → F)) (N : ℕ) : Prop :=
  ∀ i, (S.image fun x => x i).card ≤ N

def tails (S : Finset (Fin (n+1) → F)) : Finset (Fin n → F) := S.image Fin.tail

def long (S : Finset (Fin (n+1) → F)) (b : ℕ) :=
  (tails S).filter fun z => b < (S.filter fun x => Fin.tail x = z).card

theorem relations_tail (hS : Relations S h b) : Relations (tails S) h b := by
  intro π
  obtain ⟨P,hp,hd,he⟩ := hS (Fin.succ ∘ π)
  refine ⟨P,hp,hd,fun z hz => ?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact he x hx

theorem relations_long (hS : Relations S (h+1) b) : Relations (long S b) h b := by
  intro π
  let ρ : Fin (h+1) → Fin (n+1) := Fin.cons 0 (Fin.succ ∘ π)
  obtain ⟨P,hp,hd,he⟩ := hS ρ
  let Q := finSuccEquiv F h P
  have hq : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hp
  have ht := Polynomial.leadingCoeff_ne_zero.mpr hq
  have hu : Q.leadingCoeff.totalDegree + Q.natDegree ≤ b :=
    (totalDegree_coeff_finSuccEquiv_add_le P Q.natDegree ht).trans hd
  refine ⟨Q.leadingCoeff,ht,by omega,fun z hz => ?_⟩
  let R := Q.map (eval (z ∘ π))
  by_contra hh
  have hr : R ≠ 0 := by
    intro hz'
    apply hh
    rw [Polynomial.leadingCoeff,← Polynomial.coeff_map,show Q.map _ = _ from hz',
      Polynomial.coeff_zero]
  apply Nat.not_lt_of_ge ((le_trans ?_ (R.roots.toFinset_card_le.trans R.card_roots')).trans
    (Polynomial.natDegree_map_le.trans (show Q.natDegree ≤ b by omega))) (mem_filter.mp hz).2
  refine card_le_card_of_injOn _ (fun x hx => ?_) (tail_inj S z)
  obtain ⟨hx',he'⟩ := mem_filter.mp hx
  have hc : Fin.cons (x 0) (z ∘ π) = x ∘ ρ := by
    subst z
    funext i
    cases i using Fin.cases <;> simp [ρ,Fin.tail]
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hr).mpr
  change Polynomial.eval (x 0) R = 0
  rw [show R = _ from rfl,← eval_eq_eval_mv_eval',hc]
  exact he _ hx'

end BeyondBox.Grid
