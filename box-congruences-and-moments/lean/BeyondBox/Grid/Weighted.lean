module

public import BeyondBox.Grid.Fibres

/-!
# A weighted polynomial grid bound

The proof keeps the total degree in the constant. It works for an
arbitrary integral domain and includes empty labelled sets.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.Grid

variable {α R : Type*} [Fintype α] {n : ℕ} [CommRing R] [IsDomain R]
  {W : ℝ} {u : α → R}

set_option maxHeartbeats 600000 in
theorem weighted (hw : 0 ≤ W) (hm : Mass u W)
    {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (E : Finset (Fin n → α))
    (hE : ∀ x ∈ E, eval (u ∘ x) f = 0) :
    (E.card : ℝ) * Fintype.card α ≤ f.totalDegree * W * (Fintype.card α : ℝ)^n := by
  induction n with
  | zero =>
    have he : E = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have h := hE x hx
      rw [f.eq_C_of_isEmpty] at h hf
      rw [eval_C] at h
      exact C_ne_zero.mp hf h
    simp only [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  | succ n ih =>
    let P := finSuccEquiv R n f
    let g := P.leadingCoeff
    have hP : P ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hf
    have hg : g ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hd : (g.totalDegree : ℝ) + P.natDegree ≤ f.totalDegree := by
      exact_mod_cast (show g.totalDegree + P.natDegree ≤ f.totalDegree from
        totalDegree_coeff_finSuccEquiv_add_le f P.natDegree hg)
    let bad (z : Fin n → α) := eval (u ∘ z) g = 0
    let A := univ.filter bad
    let B := univ.filter (fun z => ¬ bad z)
    let s := E.filter fun x => bad (Fin.tail x)
    let t := E.filter fun x => ¬ bad (Fin.tail x)
    let N := (Fintype.card α : ℝ)
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have ha := ih hg A (fun x hx => (mem_filter.mp hx).2)
    have hs : (s.card : ℝ) ≤ g.totalDegree * W * N^n :=
      (tail_bound s A fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans ha
    have hb : (B.card : ℝ) ≤ N^n := by
      have h := card_filter_le (univ : Finset (Fin n → α)) fun z => ¬ bad z
      rw [card_univ,Fintype.card_fun,Fintype.card_fin] at h
      unfold N
      exact_mod_cast h
    have hb' (x) (hx : x ∈ t) : Fin.tail x ∈ B := mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hx).2⟩
    have ht : (t.card : ℝ) ≤ N^n * (P.natDegree * W) := by
      refine (count_by_targets t Fin.tail B hb' (by positivity) ?_).trans
        (mul_le_mul_of_nonneg_right hb (by positivity))
      intro z hz
      exact regular_fibre hw hm f t (fun x hx => hE x (mem_filter.mp hx).1) z
        (mem_filter.mp hz).2
    have he : (E.card : ℝ) = s.card + (t.card : ℝ) := by
      rw [← Nat.cast_add, show s.card + t.card = E.card from
        card_filter_add_card_filter_not (s := E) (fun x => bad (Fin.tail x))]
    rw [he]
    refine (mul_le_mul_of_nonneg_right (add_le_add hs ht) hN).trans ?_
    change _ ≤ f.totalDegree * W * N^(n+1)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd hw) (pow_nonneg hN (n+1)))
    ring

theorem tuples (hw : 0 ≤ W) (hm : Mass u W)
    {f : MvPolynomial (Fin (n+1)) R} (hf : f ≠ 0) (E : Finset (Fin (n+1) → α))
    (hE : ∀ x ∈ E, eval (u ∘ x) f = 0) :
    (E.card : ℝ) ≤ f.totalDegree * W * (Fintype.card α : ℝ)^n := by
  rcases isEmpty_or_nonempty α with h|h
  · have he : E = ∅ := eq_empty_iff_forall_notMem.mpr fun x _ => isEmptyElim (x 0)
    rw [he,card_empty,Nat.cast_zero]
    positivity
  have hl := weighted hw hm hf E hE
  rw [pow_succ, ← mul_assoc] at hl
  exact le_of_mul_le_mul_right hl (by positivity)

end BeyondBox.Grid
