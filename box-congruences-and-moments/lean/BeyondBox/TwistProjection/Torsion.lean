module

public import BeyondBox.TwistProjection.Points
public import Mathlib.Data.Fintype.Option

/-!
# The torsion labels on all sufficiently large positive twists
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistProjection

open TwistAsymptotic TwistKummer.Geometric

variable {A B : ℤ} {h : 4*A^3+27*B^2 ≠ 0} {d : ℕ}

/-- Beyond the exceptional twists all affine rational torsion lies
above a rational branch point. -/
def BranchOnly (h : 4*A^3+27*B^2 ≠ 0) (d : ℕ) : Prop :=
  ∀ x y, On A B d x y → IsOfFinAddOrder (point h d x y) → y = 0

theorem branch_threshold (h : 4*A^3+27*B^2 ≠ 0) :
    ∃ D₀ : ℝ, ∀ d : ℕ, Squarefree d → D₀ < d → BranchOnly h d := by
  obtain ⟨N,hN⟩ := (torsion_finite h).bddAbove
  refine ⟨N,?_⟩
  intro d hd hl x y he ht
  by_contra hy
  have hb : (d : ℤ) ≤ N := hN ⟨Int.squarefree_natCast.mpr hd,x,y,hy,he,ht⟩
  exact hl.not_ge (by exact_mod_cast hb)

abbrev Roots (A B : ℤ) := Option ↥(finiteBranches A B)

def labels (A B : ℤ) : Fin (branchCount A B) ≃ Roots A B :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Option ↥(finiteBranches A B)) = branchCount A B by
    rw [Fintype.card_option,Fintype.card_coe,branchCount])).symm

theorem branch_on (d : ℕ) (r : ↥(finiteBranches A B)) : On A B d r 0 := by
  have he := (branches_exact A B r).mp r.property
  exact on_iff.mpr (by simp [he])

namespace Coordinates

variable (D : Coordinates h d) {P : D.G}

def branch : Roots A B → D.G
  | none => 0
  | some r => D.lift (branch_on d r)

theorem branch_injective : Function.Injective D.branch := by
  rintro (_|x) (_|y) he
  · rfl
  · exact ((D.lift_ne (branch_on d y)) he.symm).elim
  · exact ((D.lift_ne (branch_on d x)) he).elim
  · have hx : (x : ℚ) = y :=
      (D.lift_x (branch_on d x)).symm.trans ((congrArg D.x he).trans (D.lift_x (branch_on d y)))
    exact congrArg some (Subtype.ext hx)

theorem branch_two (r : Roots A B) : 2 • D.branch r = 0 := by
  cases r with
  | none => simp [branch]
  | some x =>
    have hn := point_neg h d x 0
    rw [neg_zero] at hn
    have hp : D.branch (some x) = -D.branch (some x) := Subtype.ext hn
    rw [two_nsmul]
    exact eq_neg_iff_add_eq_zero.mp hp

theorem branch_kernel (r : Roots A B) : D.q (D.branch r) = 0 := by
  have he := congrArg D.q (D.branch_two r)
  rw [map_nsmul,map_zero] at he
  funext i
  have := congrFun he i
  simp only [two_nsmul,Pi.add_apply,Pi.zero_apply] at this ⊢
  omega

theorem kernel_exact (hd : BranchOnly h d) (P : D.G) :
    D.q P = 0 ↔ ∃ i : Fin (branchCount A B), D.branch (labels A B i) = P := by
  constructor
  · intro hz
    suffices ∃ r, D.branch r = P by
      obtain ⟨r,hr⟩ := this
      exact ⟨(labels A B).symm r,by rw [Equiv.apply_symm_apply,hr]⟩
    by_cases hp : P = 0
    · exact ⟨none,hp.symm⟩
    obtain ⟨y,he,hy⟩ := D.affine P hp
    have ht := D.torsion P hz
    rw [← hy] at ht
    obtain rfl := hd _ _ he ht
    have hm := on_iff.mp he
    have hr : D.x P ∈ finiteBranches A B :=
      (branches_exact A B _).mpr (by simpa using hm.symm)
    exact ⟨some ⟨_,hr⟩,Subtype.ext hy⟩
  · rintro ⟨i,rfl⟩
    exact D.branch_kernel _

theorem unbranched (hp : D.q P ≠ 0) :
    ∃ y, On A B d (D.x P) y ∧ point h d (D.x P) y = P.val ∧ y ≠ 0 := by
  obtain ⟨y,he,hy⟩ := D.affine P (D.nonzero_of_q hp)
  refine ⟨y,he,hy,?_⟩
  rintro rfl
  have he' := on_iff.mp he
  have hr := (branches_exact A B (D.x P)).mpr (by simpa using he'.symm)
  have hP : D.branch (some ⟨D.x P,hr⟩) = P := Subtype.ext hy
  exact hp (hP ▸ D.branch_kernel (some ⟨_,hr⟩))

theorem branch_invariant (hq : D.Quadratic) (P : D.G) (r : Roots A B) :
    D.H (P + D.branch r) = D.H P := by
  have ht := hq 2 (P + D.branch r)
  rw [smul_add,D.branch_two,add_zero,hq] at ht
  norm_num at ht
  linarith

end Coordinates
end BeyondBox.TwistProjection
