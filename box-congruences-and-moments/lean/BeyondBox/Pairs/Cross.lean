module

public import BeyondBox.Pairs.Octet

/-!
# The equal-sum condition uses one signed sixteen-tuple per ordered pair
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

namespace Octet

abbrev Match := Octet × Octet

def pairs (s : Finset ℤ) : Finset Match :=
  (totals s).biUnion fun r => layer s r ×ˢ layer s r

def merge (t : Match) : Freq := Sum.elim t.1 fun i => -t.2 i

def cross (a : ℤ → ℂ) (t : Match) :=
  (coeff a t.1 * (starRingEnd ℂ) (coeff a t.2)).re

variable {s : Finset ℤ} {t : Match} {C : ℝ}

theorem have_match (h : t ∈ pairs s) :
    ∃ r, t.1 ∈ layer s r ∧ t.2 ∈ layer s r := by
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp h
  exact ⟨r,mem_product.mp hr⟩

theorem injective : Function.Injective merge := by
  intro t u h
  exact Prod.ext (funext fun i => congrFun h (.inl i))
    (funext fun i => neg_injective (congrFun h (.inr i)))

theorem merged {B : Band n} (h : t ∈ pairs s)
    (hs : ∀ k ∈ s, |(k:ℝ)| ≤ B.H ∧ ∀ j, B.b j < |(k:ℝ)|) : B.good (merge t) := by
  obtain ⟨r,hu,hv⟩ := have_match h
  have he (i) : |(merge t i:ℝ)| ≤ B.H ∧ ∀ j, B.b j < |(merge t i:ℝ)| := by
    cases i with
    | inl i => exact hs _ (entry hu i)
    | inr i => simpa only [merge,Sum.elim_inr,Int.cast_neg,abs_neg] using hs _ (entry hv i)
  refine ⟨?_,fun i => (he i).1,fun j i => (he i).2 j⟩
  rw [Fintype.sum_sum_type]
  simp only [merge,Sum.elim_inl,Sum.elim_inr,sum_neg_distrib]
  change freq t.1 + -freq t.2 = 0
  rw [at_freq hu,at_freq hv,add_neg_cancel]

theorem energy (s : Finset ℤ) (a : ℤ → ℂ) :
    ∑ r ∈ totals s, ‖∑ v ∈ layer s r, coeff a v‖^2 = ∑ t ∈ pairs s, cross a t := by
  have hd : (↑(totals s) : Set ℤ).PairwiseDisjoint (fun r => layer s r ×ˢ layer s r) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro t ht ht'
    exact hij ((at_freq (mem_product.mp ht).1).symm.trans (at_freq (mem_product.mp ht').1))
  rw [pairs,sum_biUnion hd]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_product,Complex.sq_norm,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj]
  simp only [map_sum,sum_mul,mul_sum,Complex.re_sum,cross]
  exact sum_comm

theorem cross_le {a : ℤ → ℂ} (ha : ∀ k ∈ s, ‖a k‖ ≤ C) (ht : t ∈ pairs s) :
    |cross a t| ≤ C^16 := by
  obtain ⟨r,hu,hv⟩ := have_match ht
  have he {v} (h : v ∈ layer s r) : ‖coeff a v‖ ≤ C^8 := by
    rw [coeff,norm_prod]
    have hl := prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg _)
      (fun i _ => ha (v i) (entry h i))
    simpa only [prod_const,card_univ,Fintype.card_fin] using hl
  rw [cross,show 16 = 8+8 by rfl,pow_add]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (he hu) (he hv) (norm_nonneg _) (by positivity)

end Octet

end BeyondBox.Pairs
