module

public import BeyondBox.Curves.Sumsets
public import BeyondBox.Jacobian.Hypersurface

/-!
# Counting all exceptional tuples at once

A path through a tuple contributes to a single polynomial grid,
irrespective of which sum the tuple determines. Thus the cost for
the exceptional locus does not acquire a sumset factor.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Curves

variable {α L H : Type*} [Fintype α] [Field L] [AddCommGroup H] [DecidableEq H]
  {P : L[X]} {k n : ℕ} {u : α → L} {W B : ℝ}

universe v

theorem all_degrees (n k : ℕ) :
    ∃ b : ℕ, ∀ (L : Type v) [Field L], (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
      ∀ P : L[X], P.natDegree = n+1 →
      ∃ H : MvPolynomial (Fin (n+1)) L, H ≠ 0 ∧ H.totalDegree ≤ b ∧
        ∀ u, Moves P k u → MvPolynomial.eval u H = 0 := by
  by_cases h : n = 0
  · subst n
    refine ⟨0,fun L _ _ P hd => ⟨1,one_ne_zero,by simp,?_⟩⟩
    rintro u ⟨f,z,_,_,he,i,hi⟩
    rw [sum_eq_single i (fun j _ hji => False.elim (hji (by omega))) (fun h => False.elim (h (mem_univ _)))] at he
    have hz := congrArg natDegree he
    have hd' : P.natDegree = 1 := hd
    rw [natDegree_C,natDegree_comp,hd',one_mul] at hz
    exact False.elim (hi hz)
  obtain ⟨b,hb⟩ := hypersurface (ι := Fin (n+1)) (by rw [Fintype.card_fin]; omega) k
  refine ⟨b,fun L _ hp P hd => hb L hp P ?_⟩
  rwa [Fintype.card_fin]

def fibreSum (v : α → H) (x : Fin n → α) := ∑ i, v (x i)

/-- The count needed from the sparse comparison on the fixed sums.
It suffices to count a superset of the tuples without parameter motion. -/
def Slices (P : L[X]) (k e : ℕ) (u : α → L) (v : α → H) (B : ℝ) : Prop :=
  ∀ y : H, ∀ E : Finset (Fin e → α),
    (∀ x ∈ E, fibreSum v x = y) → (∀ x ∈ E, ¬ Moves P k (u ∘ x)) → (E.card : ℝ) ≤ B

theorem moments (hw : 0 ≤ W) (hu : Grid.Mass u W) (hb : 0 ≤ B)
    {v : α → H} {S : Finset H} (hs : ∀ x : Fin (n+1) → α, fibreSum v x ∈ S)
    (hc : Slices P k (n+1) u v B)
    {Q : MvPolynomial (Fin (n+1)) L} (hq : Q ≠ 0)
    (hj : ∀ z, Moves P k z → MvPolynomial.eval z Q = 0) :
    (Fintype.card α : ℝ)^(n+1) ≤
      (S.card : ℝ) * B + Q.totalDegree * W * (Fintype.card α : ℝ)^n := by
  let moving (x : Fin (n+1) → α) := Moves P k (u ∘ x)
  let E := univ.filter fun x => ¬moving x
  let X := univ.filter moving
  have he : (E.card : ℝ) ≤ S.card * B := by
    refine count_by_targets E (fibreSum v) S (fun x _ => hs x) hb fun y _ => ?_
    exact hc y _ (fun _ hx => (mem_filter.mp hx).2)
      (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2)
  have hx := Grid.tuples hw hu hq X (fun _ hm => hj _ (mem_filter.mp hm).2)
  have h₀ : E.card + X.card = Fintype.card α ^ (n+1) := by
    rw [add_comm]
    refine (card_filter_add_card_filter_not (s := univ) moving).trans ?_
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
  rw [← Nat.cast_pow,← h₀,Nat.cast_add]
  exact add_le_add he hx

end BeyondBox.Curves
