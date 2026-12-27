module

public import BeyondBox.ArithmeticChart.Univariate

/-!
# A bounded eliminant found by strictly decreasing the specialized degree
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {m M d k a r : ℕ} {F : Type*} [Field F] {x : Fin m → F} {z : F}
  {P : Finset (Form (Fin (m+1)))} {H : OneVar (Fin m)}

theorem positive_of_root {f : F[X]} (hf : f ≠ 0) (hz : f.eval z = 0) :
    0 < f.natDegree := by
  by_contra! hn
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
  rw [he,eval_C] at hz
  exact hf (he.trans (by rw [hz,C_0]))

/-- Budget at a node with a substitutions used as coefficient bound,
input degree d and at most k degree drops still possible. -/
def growth (d a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => max a (growth d (d+(a+1)*d) k)

def Rest (x : Fin m → F) (P : Finset (Form (Fin (m+1)))) (H : OneVar (Fin m)) (r d : ℕ) :=
  ∀ Q ∈ P, fibre x (reduceBy H (dropFirst Q) r d) = 0

/-- Repeatedly replace the current equation by a nonzero specialized
remainder. Every new equation still vanishes at the specified last digit. -/
theorem pivot (hs : ∀ Q ∈ P, Cost M d Q) (hx : Fin.cons z x ∈ locus P F)
    (hH : Short M a H) (hk : (fibre x H).natDegree ≤ k) (hn : fibre x H ≠ 0)
    (hz : (fibre x H).eval z = 0) :
    ∃ (B : OneVar (Fin m)) (r : ℕ), Short M (growth d a k) B ∧ 0 < r ∧ r ≤ k ∧
      (fibre x B).natDegree = r ∧ (fibre x B).eval z = 0 ∧ Rest x P B r d := by
  induction k generalizing H a with
  | zero => exact False.elim ((positive_of_root hn hz).not_ge hk)
  | succ k ih =>
    let r := (fibre x H).natDegree
    have hr : 0 < r := positive_of_root hn hz
    by_cases h : Rest x P H r d
    · exact ⟨H,r,hH.mono (by rw [growth]; exact le_max_left _ _),hr,hk,rfl,hz,h⟩
    unfold Rest at h
    push Not at h
    obtain ⟨Q,hQ,hq⟩ := h
    let B := reduceBy H (dropFirst Q) r d
    have hb : (fibre x B).natDegree ≤ k := by
      have he := (hs Q hQ).fibre_degree x
      have hk' : r ≤ k+1 := hk
      unfold B
      rw [fibre_reduce]
      have hh := reduce_degree hr (rfl : (fibre x H).natDegree = r)
        (k := d) (q := fibre x (dropFirst Q)) (by omega)
      omega
    have hl : (fibre x H).coeff r ≠ 0 := leadingCoeff_ne_zero.mpr hn
    have hB : (fibre x B).eval z = 0 := by
      unfold B
      rw [fibre_reduce,reduce_eval hz hl,fibre_result]
      exact hx Q hQ
    obtain ⟨U,j,hu,hj,hjk,hd,hz',hR⟩ := ih (hH.reduce (hs Q hQ).dropped r d) hb hq hB
    refine ⟨U,j,hu.mono ?_,hj,hjk.trans (Nat.le_succ _),hd,hz',hR⟩
    rw [growth]
    exact le_max_right _ _

theorem eliminant (hs : ∀ Q ∈ P, Cost M d Q) (hx : Fin.cons z x ∈ locus P F)
    (hn : ∃ Q ∈ P, fibre x (dropFirst Q) ≠ 0) :
    ∃ (B : OneVar (Fin m)) (r : ℕ), Short M (growth d d d) B ∧ 0 < r ∧ r ≤ d ∧
      (fibre x B).natDegree = r ∧ (fibre x B).eval z = 0 ∧ Rest x P B r d := by
  obtain ⟨Q,hQ,h⟩ := hn
  exact pivot hs hx (hs Q hQ).dropped ((hs Q hQ).fibre_degree x) h (by
    rw [fibre_result];exact hx Q hQ)

/-- If the leading coefficient and the remainder equations are preserved,
every root of the new eliminant solves the original equations. -/
theorem Rest.roots (h : Rest x P H r d) (hl : evaluate x (H.coeff r) ≠ 0)
    (hz : (fibre x H).eval z = 0) : Fin.cons z x ∈ locus P F := by
  intro Q hQ
  have hh := h Q hQ
  rw [fibre_reduce] at hh
  rw [← fibre_result,← reduce_eval hz (show (fibre x H).coeff r ≠ 0 from
    by rw [fibre_coeff]; exact hl) _ d,hh,eval_zero]

end BeyondBox.ArithmeticChart
