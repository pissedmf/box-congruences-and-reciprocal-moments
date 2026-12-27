module

public import BeyondBox.ExpansionReduction.Oriented
public import BeyondBox.ExpansionReduction.Grid
public import Mathlib.Tactic.Choose

/-!
# Degree and leading coefficient are constant along the grid
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

open Function

variable {ι K : Type*} [DecidableEq ι] [Field K]
variable {S : ι → Finset K} {F : MvPolynomial ι K} {v w : ι → K} {i j : ι}

def AllAligned (S : ι → Finset K) (F : MvPolynomial ι K) : Prop :=
  ∀ v, InGrid S v → ∀ i j, i ≠ j → Aligned (plane F v i j)

lemma AllAligned.simple (h : AllAligned S F) (hv : InGrid S v) (hi : i ≠ j) :
    SimplePlane (plane F v i j) :=
  simple_of_pair (h v hv i j hi) (by rw [swap_plane hi]; exact h v hv j i hi.symm)

lemma AllAligned.step (h : AllAligned S F) (hv : InGrid S v) (i j : ι) (t : K) :
    (axis F v i).natDegree = (axis F (update v j t) i).natDegree ∧
    (0 < (axis F v i).natDegree →
      (axis F v i).leadingCoeff = (axis F (update v j t) i).leadingCoeff) := by
  by_cases hi : i = j
  · subst j
    simp [axis_update]
  have hh := simple_sections (h.simple hv hi) (v j) t
  rw [plane_section hi, update_eq_self, plane_section hi] at hh
  exact hh

variable [Fintype ι]

lemma AllAligned.invariant (h : AllAligned S F) (hv : InGrid S v) (hw : InGrid S w) (i : ι) :
    (axis F v i).natDegree = (axis F w i).natDegree ∧
    (0 < (axis F v i).natDegree → (axis F v i).leadingCoeff = (axis F w i).leadingCoeff) := by
  refine grid_walk (P := fun x => (axis F v i).natDegree = (axis F x i).natDegree ∧
    (0 < (axis F v i).natDegree → (axis F v i).leadingCoeff = (axis F x i).leadingCoeff))
    hv hw ⟨rfl, fun _ => rfl⟩ ?_
  intro x hx ih j t _
  obtain ⟨hd,hl⟩ := h.step hx i j t
  exact ⟨ih.1.trans hd, fun h0 => (ih.2 h0).trans (hl (h0.trans_eq ih.1))⟩

lemma AllAligned.inactive (h : AllAligned S F) (hv : InGrid S v)
    (hz : ∀ i, (axis F v i).natDegree = 0) (hw : InGrid S w) :
    MvPolynomial.eval w F = MvPolynomial.eval v F := by
  refine grid_walk (P := fun x => MvPolynomial.eval x F = MvPolynomial.eval v F) hv hw rfl ?_
  intro x hx ih j t _
  have hd := ((h.invariant hv hx j).1.symm.trans (hz j))
  rw [← axis_eval, ← ih, ← axis_self F x j, eq_C_of_natDegree_eq_zero hd, eval_C, eval_C]

private lemma same_top {e : ℕ} {P Q : K[X]} (he : 0 < e)
    (h : P.natDegree = Q.natDegree ∧ (0 < P.natDegree → P.leadingCoeff = Q.leadingCoeff))
    (hd : P.natDegree ≤ e) : P.coeff e = Q.coeff e := by
  rcases hd.eq_or_lt with hd|hd
  · have hh := h.2 (he.trans_eq hd.symm)
    unfold Polynomial.leadingCoeff at hh
    rw [← h.1, hd] at hh
    exact hh
  · rw [coeff_eq_zero_of_natDegree_lt hd, coeff_eq_zero_of_natDegree_lt (h.1.symm.trans_lt hd)]

/-- Along any coordinate j each active i-row changes only by translation. The
e-th power of the translation slope is forced by the two leading coefficients. -/
lemma AllAligned.slopes (h : AllAligned S F) (hv : InGrid S v) (he : 0 < (axis F v i).natDegree) :
    ∃ a : (ι → K) → ι → K,
      (∀ x, InGrid S x → ∀ j t, axis F (update x j t) i =
         (axis F x i).comp (X + C (a x j * (t - x j)))) ∧
      (∀ x, InGrid S x → ∀ y, InGrid S y → ∀ j,
         (a x j)^(axis F v i).natDegree = (a y j)^(axis F v i).natDegree) := by
  let e := (axis F v i).natDegree
  let l := (axis F v i).leadingCoeff
  have hstep : ∀ (x : ι → K) (j : ι), ∃ a : K, InGrid S x →
      (∀ t, axis F (update x j t) i = (axis F x i).comp (X+C (a*(t-x j)))) ∧
      (i = j → a = 0) ∧ (i ≠ j → (axis F x j).natDegree ≤ e ∧
        (axis F x j).coeff e = a^e*l) := by
    intro x j
    by_cases hx : InGrid S x
    · by_cases hi : i = j
      · subst j
        exact ⟨0, fun _ => by simp [axis_update]⟩
      have hd := h.invariant hv hx i
      have hh : 0 < (sectionAt (plane F x i j) (x j)).natDegree := by
        rw [plane_section hi, update_eq_self]
        exact he.trans_eq hd.1
      obtain ⟨a,ha⟩ := simple_transport (h.simple hx hi) (x i) (x j) hh
      simp only [swap_plane hi, plane_section hi, plane_section (Ne.symm hi), update_eq_self,
        ← hd.1, ← hd.2 he] at ha
      exact ⟨a, fun _ => ⟨ha.1, fun hh => (hi hh).elim, fun _ => ha.2⟩⟩
    · exact ⟨0, fun h' => (hx h').elim⟩
  choose a ha using hstep
  refine ⟨a, fun x hx j => (ha x j hx).1, ?_⟩
  intro x hx y hy j
  by_cases hi : i = j
  · rw [(ha x j hx).2.1 hi, (ha y j hy).2.1 hi]
  obtain ⟨hxd,hx'⟩ := (ha x j hx).2.2 hi
  have hy' := ((ha y j hy).2.2 hi).2
  exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt he))
    (hx'.symm.trans ((same_top he (h.invariant hx hy j) hxd).trans hy'))

end BeyondBox.ExpansionReduction
