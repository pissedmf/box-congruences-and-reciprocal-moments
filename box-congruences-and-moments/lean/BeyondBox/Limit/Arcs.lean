module

public import BeyondBox.Dilation.Anchored

/-!
# A common formulation for all choices at the arc endpoints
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

def strict (α u l : ℝ) (w : ℕ) :=
  ∃ z : ℤ, α*w-z ∈ Set.Ioo u (u+l)

def closed (α u l : ℝ) (w : ℕ) :=
  ∃ z : ℤ, α*w-z ∈ Set.Icc u (u+l)

/-- The two boundary choices may even vary with w. -/
structure ArcTest (α u l : ℝ) (P : ℕ → Prop) : Prop where
  includes : ∀ w, strict α u l w → P w
  excludes : ∀ w, P w → closed α u l w

theorem on_closed (α u l : ℝ) : ArcTest α u l (closed α u l) := by
  refine ⟨?_,fun _ => id⟩
  rintro w ⟨z,hz⟩
  exact ⟨z,Set.Ioo_subset_Icc_self hz⟩

theorem half_open (α u l : ℝ) : ArcTest α u l (inside α u l) := by
  constructor
  · rintro w ⟨z,hz⟩
    exact ⟨z,Set.Ioo_subset_Ico_self hz⟩
  rintro w ⟨z,hz⟩
  exact ⟨z,Set.Ico_subset_Icc_self hz⟩

def rect (P : ℕ → Prop) (X A B : ℝ) :=
  ((segmentN ⌊A*X⌋₊) ×ˢ (segmentN ⌊B*X⌋₊)).filter (fun p => P (p.1*p.2))

theorem mem_rect :
    (i,j) ∈ rect P X A B ↔ (0 < i ∧ i ≤ ⌊A*X⌋₊) ∧ (0 < j ∧ j ≤ ⌊B*X⌋₊) ∧ P (i*j) := by
  simp only [rect,mem_filter,mem_product,segmentN,mem_Icc,and_assoc]
  rfl

theorem close (hp : ArcTest α u (c/X) P) (hx : 0 < X) (he : 0 < η)
    (h : |α-(r:ℝ)| * w ≤ η/(2*X)) :
    (inside (r:ℝ) (u+η/X) ((c-2*η)/X) w → P w) ∧
    (P w → inside (r:ℝ) (u-η/X) ((c+2*η)/X) w) := by
  have hu : |α*w-(r:ℝ)*w| ≤ η/(2*X) := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) w)]
    exact h
  have hi : η/(2*X) < η/X := div_lt_div_of_pos_left he hx (by linarith)
  rw [abs_le] at hu
  constructor
  · rintro ⟨z,h₁,h₂⟩
    apply hp.includes
    rw [sub_div,mul_div_assoc] at h₂
    exact ⟨z,by linarith,by linarith⟩
  intro hw
  obtain ⟨z,h₁,h₂⟩ := hp.excludes w hw
  refine ⟨z,by linarith,?_⟩
  rw [add_div,mul_div_assoc]
  linarith

end Limit

end BeyondBox.Pairs
