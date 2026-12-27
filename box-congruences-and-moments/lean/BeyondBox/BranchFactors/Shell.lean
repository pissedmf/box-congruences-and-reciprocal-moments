module

public import BeyondBox.BranchFactors.Angle
public import BeyondBox.BranchFactors.Strip

/-!
# A uniform annular bound for the real branch sublevel set
-/

@[expose] public section

noncomputable section

open Finset Real MeasureTheory Set
open scoped Classical

namespace BeyondBox.BranchFactors

open scoped ENNReal
variable {B a : ℕ} {f : ℝ × ℝ → ℝ}

def region (f : ℝ × ℝ → ℝ) := {x | 0 < |f x| ∧ |f x| ≤ 1}

def height (x : ℝ × ℝ) := max |x.1| |x.2|

def shell (f : ℝ × ℝ → ℝ) (R : ℝ) :=
  {x | x ∈ region f ∧ R ≤ height x ∧ height x ≤ 2*R}

def Homogeneous (f : ℝ × ℝ → ℝ) (B : ℕ) : Prop :=
  ∀ r x y : ℝ, f (r*x,r*y) = r^B * f (x,y)

theorem sector_bound (ha : 0 < a) (hf : Homogeneous f B)
    (h : OrderBound (fun t => f (1,t)) a) :
    ∃ (C : ℝ) (S : Finset ℝ), 0 < C ∧ ∀ R : ℝ, 0 < R →
      ∀ x y : ℝ, R ≤ |x| → |x| ≤ 2*R → |y| ≤ |x| → |f (x,y)| ≤ 1 →
      (x,y) ∈ strips S (2*R) (2*R * (C * R ^ (-(B:ℝ)/a))) := by
  obtain ⟨C,S,hc,hh⟩ := h.windows ha B
  refine ⟨C,S,hc,?_⟩
  intro R hR x y hl hu hy hx
  have hp := hR.trans_le hl
  have hn := abs_pos.mp hp
  have ht : y/x ∈ Set.Icc (-1:ℝ) 1 :=
    abs_le.mp (by rw [abs_div]; exact (div_le_one hp).mpr hy)
  have he : |f (1,y/x)| * R^B ≤ 1 := by
    have hz := hf x 1 (y/x)
    rw [mul_one,mul_div_cancel₀ _ hn] at hz
    rw [hz,abs_mul,abs_pow,mul_comm] at hx
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR.le hl _) (abs_nonneg _)) hx
  obtain ⟨c,hs,hw⟩ := hh R hR _ ht he
  refine mem_iUnion₂.mpr ⟨c,hs,abs_le.mp hu,?_⟩
  change |y-c*x| ≤ _
  rw [show y-c*x = x*(y/x-c) by rw [mul_sub,mul_div_cancel₀ _ hn,mul_comm x c],abs_mul]
  exact mul_le_mul hu hw (abs_nonneg _) (by positivity)

/-- The two slope charts cover the plane off the origin. No Jacobian
comparison is assumed here. Fubini on the covering strips suffices. -/
theorem shell_bound (ha : 0 < a) (hf : Homogeneous f B)
    (h₁ : OrderBound (fun t => f (1,t)) a) (h₂ : OrderBound (fun t => f (t,1)) a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 < R →
      volume (shell f R) ≤ ENNReal.ofReal (K * R ^ (2-(B:ℝ)/a)) := by
  have hf' : Homogeneous (f ∘ Prod.swap) B := fun r x y => hf r y x
  obtain ⟨C,S,hc,hs⟩ := sector_bound ha hf h₁
  obtain ⟨D,U,hd,hu⟩ := sector_bound ha hf' h₂
  refine ⟨16 * (S.card * C + U.card * D),by positivity,?_⟩
  intro R hR
  let W := fun c => 2*R * (c * R ^ (-(B:ℝ)/a))
  have hc' : 0 ≤ W C := by unfold W; positivity
  have hd' : 0 ≤ W D := by unfold W; positivity
  have hsub : shell f R ⊆ strips S (2*R) (W C) ∪
      Prod.swap ⁻¹' strips U (2*R) (W D) := by
    rintro ⟨x,y⟩ ⟨hx,hl,hh⟩
    change R ≤ max |x| |y| at hl
    change max |x| |y| ≤ 2*R at hh
    rcases le_total |y| |x| with hxy|hxy
    · rw [max_eq_left hxy] at hl hh
      exact Or.inl (hs R hR x y hl hh hxy hx.2)
    · rw [max_eq_right hxy] at hl hh
      exact Or.inr (hu R hR y x hl hh hxy hx.2)
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_
  rw [swap_strips]
  refine (add_le_add (strips_volume S hc') (strips_volume U hd')).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    rpow_sub hR (2:ℝ) ((B:ℝ)/a),rpow_two]
  unfold W
  rw [neg_div,rpow_neg hR.le]
  congr 1
  ring

end BeyondBox.BranchFactors
