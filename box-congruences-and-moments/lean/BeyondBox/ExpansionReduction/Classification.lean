module

public import BeyondBox.ExpansionReduction.Propagation
public import BeyondBox.ExpansionReduction.Form

/-!
# Exceptional coordinate planes force a global affine form
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

open Function

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable {S : ι → Finset K} {F : MvPolynomial ι K} {x v : ι → K} {i : ι} {d : ℕ}

lemma sum_affine_update (a b x : ι → K) (j : ι) (t : K) :
    (∑ k, a k * (update x j t k - b k)) =
      (∑ k, a k * (x k - b k)) + a j * (t-x j) := by
  have hh : (∑ k : ι, if k = j then a j*(t-x j) else 0) = a j*(t-x j) := by simp
  rw [← hh, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k _
  by_cases h : k = j
  · subst k
    simp
    ring
  · simp [h]

/-- Normalizing the next coefficient makes every row translation a scalar difference. -/
lemma AllAligned.constant_step (h : AllAligned S F) (hv : InGrid S v)
    (he : 0 < (axis F v i).natDegree)
    (hc : ((axis F v i).natDegree : K) ≠ 0)
    (hs : ∀ j, (axis F v i).natDegree < (S j).card) :
    ∃ a : ι → K, ∀ x, InGrid S x → ∀ j t, axis F (update x j t) i =
      (axis F x i).comp (X + C (a j * (t - x j))) := by
  let e := (axis F v i).natDegree
  let l := (axis F v i).leadingCoeff
  have hl : l * (e:K) ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt he)) hc
  obtain ⟨a,ha,hpow⟩ := h.slopes hv he
  let R := fun x => (axis F x i).coeff (e-1) / (l*e)
  have hr : ∀ x, InGrid S x → ∀ j t, R (update x j t) = R x + a x j * (t - x j) := by
    intro x hx j t
    have hd := h.invariant hv hx i
    unfold R
    rw [ha x hx, shift_next hd.1.symm he, ← hd.2 he, div_eq_iff hl, add_mul,
      div_mul_cancel₀ _ hl]
    unfold l
    ring
  refine ⟨a v, ?_⟩
  intro x hx j t
  rw [ha x hx, slopes_constant R a he hs hr hpow hv hx j]

lemma AllAligned.translate (h : AllAligned S F) (hv : InGrid S v)
    (he : 0 < (axis F v i).natDegree)
    (hc : ((axis F v i).natDegree : K) ≠ 0)
    (hs : ∀ j, (axis F v i).natDegree < (S j).card) :
    ∃ a : ι → K, ∀ x, InGrid S x →
      axis F x i = (axis F v i).comp (X + C (∑ j, a j*(x j-v j))) := by
  obtain ⟨a,ha⟩ := h.constant_step hv he hc hs
  refine ⟨a, ?_⟩
  intro x hx
  refine grid_walk (P := fun w => axis F w i =
    (axis F v i).comp (X+C (∑ j, a j*(w j-v j)))) hv hx (by simp) ?_
  intro w hw ih j t _
  rw [ha w hw, ih, Polynomial.comp_assoc, add_comp, X_comp, C_comp, sum_affine_update, C_add]
  congr 1
  ring

/-- The entire exceptional-slice classification on an independent Cartesian grid. -/
theorem all_aligned_oneForm (h : AllAligned S F) (hF : F.totalDegree ≤ d)
    (hs : ∀ j, d < (S j).card) (hc : ∀ e : ℕ, 0 < e → e ≤ d → (e : K) ≠ 0) :
    OneForm F := by
  obtain ⟨v,hv⟩ : ∃ v, InGrid S v := by
    have hh : ∀ j, ∃ x, x ∈ S j :=
      fun j => card_pos.mp (Nat.zero_lt_of_lt (hs j))
    exact ⟨fun j => Classical.choose (hh j), fun j => Classical.choose_spec (hh j)⟩
  by_cases hz : ∀ j, (axis F v j).natDegree = 0
  · refine one_form_on_grid (Q := C (MvPolynomial.eval v F)) (L := 0)
      hF (by simp) (by simp) hs ?_
    intro x hx
    rw [eval_C]
    exact h.inactive hv hz hx
  obtain ⟨j,hj⟩ := not_forall.mp hz
  have he := Nat.pos_of_ne_zero hj
  have hd := (axis_degree F v j).trans hF
  obtain ⟨a,ha⟩ := h.translate hv he (hc _ he hd) (fun k => hd.trans_lt (hs k))
  refine one_form_on_grid hF hd (linearShift_degree a v j) hs ?_
  intro x hx
  rw [← axis_self F x j, ha x hx, eval_comp, eval_add, eval_X, eval_C, linearShift_value]

end BeyondBox.ExpansionReduction
