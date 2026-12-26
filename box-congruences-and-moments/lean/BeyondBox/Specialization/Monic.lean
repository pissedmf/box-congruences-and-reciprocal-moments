module

public import BeyondBox.Specialization.Distances

/-!
# An elementary valuation bound for monic polynomials

Select a site with maximal assigned exponent, subtract its value and
divide the polynomial by the corresponding linear factor. The use of
assigned exponents makes zeros at later steps harmless. No extension
of local fields or assumption on the discriminant is needed.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Specialization

variable {p d L B : ℕ} [Fact p.Prime] {f : ℤ[X]}

theorem split_linear (hf : f.Monic) (hd : f.natDegree = d+1) (t : ℤ) :
    ∃ g : ℤ[X], g.Monic ∧ g.natDegree = d ∧
      ∀ x : ℤ, f.eval x - f.eval t = (x-t)*g.eval x := by
  have hz : f.degree ≠ 0 := by
    rw [degree_eq_natDegree hf.ne_zero,hd]
    exact_mod_cast Nat.succ_ne_zero d
  refine ⟨f /ₘ (X-C t), ?_, ?_, ?_⟩
  · exact (leadingCoeff_divByMonic_X_sub_C _ hz _).trans hf
  · rw [natDegree_divByMonic _ (monic_X_sub_C _), hd, natDegree_X_sub_C, Nat.add_sub_cancel]
  · intro x
    have h := congrArg (eval x) (modByMonic_add_div f (X - C t))
    rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_mul, eval_sub, eval_X,
      eval_C,eval_C] at h
    exact sub_eq_iff_eq_add'.mpr h.symm

theorem multiplicities (hf : f.Monic) (hd : f.natDegree = d)
    (r : ℤ) (S : Finset ℕ) (hs : S ⊆ range L)
    (w : ℕ → ℕ) (hb : ∀ i ∈ S, w i ≤ B)
    (hw : ∀ i ∈ S, (p : ℤ)^w i ∣ f.eval (r+i)) :
    ∑ i ∈ S, w i ≤ d * (B + 2 * multiplicity p L.factorial) := by
  induction d generalizing f S w with
  | zero =>
    have he := eq_one_of_monic_natDegree_zero hf hd
    subst f
    have hh (i) (hi : i ∈ S) : w i = 0 := by
      have hu := hw i hi
      rw [eval_one, padicValInt_dvd_iff] at hu
      simpa [padicValInt] using hu
    rw [sum_eq_zero hh, zero_mul]
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with h0 | hn
    · simp [h0]
    obtain ⟨t,ht,hmax⟩ := exists_max_image _ w hn
    obtain ⟨g,hg,hdg,he⟩ := split_linear hf hd (r+t)
    let w' (i : ℕ) := w i - padicValInt p ((i : ℤ)-t)
    have hw' (i) (hi : i ∈ S.erase t) : (p : ℤ)^w' i ∣ g.eval (r+i) := by
      have hne := (mem_erase.mp hi).1
      have hm := (mem_erase.mp hi).2
      have hh := dvd_sub (hw i hm)
        ((pow_dvd_pow (p : ℤ) (hmax i hm)).trans (hw t ht))
      rw [he, add_sub_add_left_eq_sub] at hh
      exact residual (by omega) hh
    have hl := ih hg hdg _ ((erase_subset _ _).trans hs) w'
      (fun i hi => (Nat.sub_le _ _).trans (hb i (mem_erase.mp hi).2)) hw'
    have he' : ∑ i ∈ S.erase t, w i ≤ ∑ i ∈ S.erase t, (w' i + padicValInt p ((i : ℤ)-t)) :=
      sum_le_sum fun i _ => by unfold w'; omega
    rw [sum_add_distrib] at he'
    rw [← add_sum_erase _ _ ht, Nat.succ_mul]
    have := distances hs ht p
    have := hb t ht
    omega

end BeyondBox.Specialization
