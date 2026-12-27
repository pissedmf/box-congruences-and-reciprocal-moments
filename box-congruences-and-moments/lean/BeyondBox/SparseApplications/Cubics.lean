module

public import BeyondBox.SparseApplications.Independent

/-!
# Cubic bounds on two sets of the same size
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Equations (Fin 2) p}

theorem reciprocal (h : ∀ x ∈ geometricPoints F, x 0 ^ 2 * x 1 = 1) :
    ¬∃ f, Geometric.Path (geometricPoints F) f := by
  rintro ⟨f,⟨j,hj⟩,hf⟩
  have he : f 0 ^ 2 * f 1 = 1 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one]
    exact h _ (hf t)
  have hn : f 0 ^ 2 * f 1 ≠ 0 := by rw [he]; exact one_ne_zero
  have ht := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Polynomial.natDegree_pow,Polynomial.natDegree_one] at ht
  fin_cases j <;> norm_num at hj <;> omega

theorem cubics (r : ℕ) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (h : ComparisonFor (Slicing.window 3) 3 K (ε/2)) :
    ∃ B : ℝ, ∀ (p : ℕ) [Fact p.Prime] (F : Equations (Fin 2) p),
      ∀ G : CurveData F 3 r, (∀ Q ∈ F, Q.totalDegree ≤ 3) →
      ∀ S : Fin 2 → Finset (ZMod p), ∀ N : ℕ, 1 ≤ N → N^3 ≤ p →
      (∀ i, (S i).card = N) → (∀ i, ((S i+S i).card : ℝ) ≤ K * (S i).card) →
      ∀ E ⊆ box S, (∀ x ∈ E, Root F x) →
        (E.card : ℝ) ≤ B * (N : ℝ)^((3 : ℝ)⁻¹ + ε) ∧
        (G.genus ≠ 0 ∨ G.places ≠ 1 ∨ (∀ x ∈ geometricPoints F, x 0 ^ 2 * x 1 = 1) →
          (E.card : ℝ) ≤ B * (N : ℝ)^ε) := by
  obtain ⟨A,hA⟩ := independent r hK (div_nonneg hε (by norm_num))
    (BoxMoments.Grid.simplex_window (by decide)) h
  let B := max 1 A
  refine ⟨B,?_⟩
  intro p hp F G hf S N hn hn' hs hd E hE hx
  have hS (i) : (S i).Nonempty := card_pos.mp (by rw [hs]; exact hn)
  have hN : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr hn
  have ht : Path.Fits (Slicing.window 3) (lengths S) p := by
    have hl : lengths S = fun _ => (N : ℝ) := funext fun i => by rw [lengths,hs]
    rw [hl]
    exact BoxMoments.Grid.simplex_fits hN (by exact_mod_cast hn')
  have hc : ((box S).card : ℝ)^(ε/2) = (N : ℝ)^ε := by
    rw [card_box]
    simp_rw [hs]
    rw [prod_const,card_univ,Fintype.card_fin,Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring
  have hbound := hA p F G (fun Q hQ => BoxMoments.Grid.simplex_supported (hf Q hQ))
    S hS hd ht E hE hx
  rw [hc] at hbound
  have hb := hbound.mono (mul_le_mul_of_nonneg_right (le_max_right 1 A) (by positivity))
  constructor
  · rw [add_comm,Real.rpow_add (zero_lt_one.trans_le hN),← mul_assoc]
    by_cases hm : ∃ f, Geometric.Path (geometricPoints F) f
    · obtain ⟨P,hP⟩ := (Geometric.classification G.curve).mp hm
      obtain ⟨i,hi⟩ := (G.hyperplane P hP).2
      have h' := hb.2 _ hP i (by rw [hi]; decide)
      simpa only [hi,hs,root,Nat.cast_ofNat] using h'
    have hB : 1 ≤ B := le_max_left _ _
    exact (hb.1 hm).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hN (by positivity)))
  intro hh
  apply hb.1
  rcases hh with hg|hi|hr
  · rw [Geometric.classification G.curve]
    exact fun ⟨P,hP⟩ => hg (G.invariants P hP).1
  · rw [Geometric.classification G.curve]
    exact fun ⟨P,hP⟩ => hi (G.invariants P hP).2
  exact reciprocal hr

end BeyondBox.SparseApplications
