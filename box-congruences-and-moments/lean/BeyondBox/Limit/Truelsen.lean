module

public import BeyondBox.Limit.Block

/-!
# Truelsen's restricted divisor problem in the range of Conjecture 2.2

The full rational window makes the extra rational type condition unnecessary.
This theorem concerns Conjecture 2.2 in arXiv:0908.4389, with both signs
of the residue represented, including zero.
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Dilation
open scoped Topology

namespace Limit

variable {α u l A B C X δ t c ε η : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}

variable {R : ℝ → ℝ → Prop}

variable {a b x y : ℝ} {f g : ℝ → ℝ → ℝ}

variable {s z d e : ℝ} {n : ℕ}

variable {p q m : ℕ}

namespace Restricted

variable {k z : ℤ}

theorem asymptotic (m : Mertens) (a : Tail.Mean) (hδ : 0 < δ) (hl : δ ≤ 1/2)
    (hs : 0 < s) (ha : 0 < A) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → |block r s X A/X - 2*s*A| < ε := by
  have hi := rational m a hδ hl ha zero_lt_one (show 0 < 2*s by positivity) he
  filter_upwards [hi,eventually_gt_atTop (2*s)] with X hx ht
  intro r hw
  rw [identity r (by linarith) ha ht]
  have hh := hx r ⟨r,hw,rfl⟩ _ _ (on_closed r (-(s/X)) (2*s/X))
  rwa [mul_one] at hh

theorem parameters (h : 0 < t) (hx : 0 < X)
    (hu : X ^ ((3:ℝ)/(2+t)) ≤ r.den) (hv : (r.den:ℝ) ≤ X ^ (3*(1+t)/(2+t))) :
    Window X ((1-t)/(2+t)) r := by
  have hp : 0 < 2+t := by linarith
  rw [rpow_def_of_pos hx] at hu hv
  constructor
  · refine le_trans ?_ hu
    conv => lhs; lhs; rw [← exp_log hx]
    rw [← exp_add]
    exact le_of_eq (by congr 1; field_simp; ring)
  refine (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans_eq ?_
  rw [← exp_add,show log X * (3*(1+t)/(2+t))+(1-t)/(2+t)*log X=log X+log X by
    field_simp; ring,exp_add,exp_log hx,sq]

/-- The normalization is by 2sAN. The conclusion is uniform over all
reduced fractions in the window, with no restriction on rational type. -/
theorem truelsen (m : Mertens) (a : Tail.Mean) (ht : 0 < t) (hl : t < 1)
    (hs : 0 < s) (ha : 0 < A) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r : ℚ,
      X ^ ((3:ℝ)/(2+t)) ≤ r.den → (r.den:ℝ) ≤ X ^ (3*(1+t)/(2+t)) →
      |block r s X A/(2*s*A*X) - 1| < ε := by
  have hd : 0 < (1-t)/(2+t) := div_pos (by linarith) (by linarith)
  have hu : (1-t)/(2+t) ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hi := asymptotic m a hd hu hs ha (show 0 < ε*(2*s*A) by positivity)
  filter_upwards [hi,eventually_gt_atTop (0:ℝ)] with X hh hx
  intro r h₁ h₂
  have hv := hh r (parameters ht hx h₁ h₂)
  have hp : 0 < 2*s*A := by positivity
  rw [mul_comm (2*s*A) X,div_mul_eq_div_div,div_sub' hp.ne',mul_one,
    abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact hv

end Restricted

end Limit

end BeyondBox.Pairs
