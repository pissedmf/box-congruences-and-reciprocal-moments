module

public import BeyondBox.Limit.Dirichlet

/-!
# Elementary Jordan content via lower and upper rectangular step functions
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

def corner (a b x y : ℝ) := if 0 < x ∧ x ≤ a ∧ 0 < y ∧ y ≤ b then (1:ℝ) else 0

/-- Signed combinations of rectangles in (0,C]² and their areas. -/
inductive Step (C : ℝ) : (ℝ → ℝ → ℝ) → ℝ → Prop
  | zero : Step C (fun _ _ => 0) 0
  | corner (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : a ≤ C) (hv : b ≤ C) :
      Step C (Limit.corner a b) (a*b)
  | add {f g : ℝ → ℝ → ℝ} {a b : ℝ} (hf : Step C f a) (hg : Step C g b) : Step C (fun x y => f x y + g x y) (a+b)
  | sub {f g : ℝ → ℝ → ℝ} {a b : ℝ} (hf : Step C f a) (hg : Step C g b) : Step C (fun x y => f x y - g x y) (a-b)

def mark (D : ℝ → ℝ → Prop) (x y : ℝ) := if D x y then (1:ℝ) else 0

/-- Jordan measurability and area in the positive quadrant. The
axes can be disregarded since the points counted have positive coordinates.
Both the upper and lower steps are required to work everywhere in the
open quadrant, including points on the boundary of D. -/
structure Jordan (D : ℝ → ℝ → Prop) (C A : ℝ) : Prop where
  bounded : ∀ x y, 0 < x → 0 < y → D x y → x ≤ C ∧ y ≤ C
  content : ∀ ε : ℝ, 0 < ε → ∃ f g a b,
    Step C f a ∧ Step C g b ∧ A-ε < a ∧ b < A+ε ∧
    ∀ x y, 0 < x → 0 < y → f x y ≤ mark D x y ∧ mark D x y ≤ g x y

def integral (P : ℕ → Prop) (X C : ℝ) (f : ℝ → ℝ → ℝ) :=
  (∑ i ∈ segmentN ⌊C*X⌋₊, ∑ j ∈ segmentN ⌊C*X⌋₊,
    if P (i*j) then f (i/X) (j/X) else 0)/X

theorem add (P : ℕ → Prop) (X C : ℝ) (f g : ℝ → ℝ → ℝ) :
    integral P X C (fun x y => f x y + g x y) = integral P X C f + integral P X C g := by
  simp only [integral,ite_add_zero,Finset.sum_add_distrib,add_div]

theorem sub (P : ℕ → Prop) (X C : ℝ) (f g : ℝ → ℝ → ℝ) :
    integral P X C (fun x y => f x y - g x y) = integral P X C f - integral P X C g := by
  have he (p : Prop) [Decidable p] (a b : ℝ) :
      (if p then a-b else 0) = (if p then a else 0) - (if p then b else 0) := by
    split <;> simp
  simp only [integral,he,Finset.sum_sub_distrib,sub_div]

theorem mono (P : ℕ → Prop) (hx : 0 < X) (C : ℝ)
    (h : ∀ x y, 0 < x → 0 < y → f x y ≤ g x y) : integral P X C f ≤ integral P X C g := by
  apply div_le_div_of_nonneg_right _ hx.le
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  split
  · have hi' := (mem_Icc.mp hi).1
    have hj' := (mem_Icc.mp hj).1
    exact h _ _ (by positivity) (by positivity)
  exact le_rfl

end Limit

end BeyondBox.Pairs
