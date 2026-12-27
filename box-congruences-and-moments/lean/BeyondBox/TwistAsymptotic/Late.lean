module

public import BeyondBox.TwistAsymptotic.Exceptional

/-!
# The combined large-prime and exceptional-test loss
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- The parameters denote H^(1/1000), the denominator square-root scale,
the cubic modulus scale and its power 2/3, respectively. -/
structure Scales (t W R R₂ : ℝ) : Prop where
  start : 1 ≤ t
  w : 0 < W
  wle : W ≤ t ^ 500
  r : t ^ 500 ≤ R
  rle : R ≤ t ^ 504
  r₂ : t ^ 300 ≤ R₂

/-- Remaining losses after the regular tests. The coefficients absorb
arbitrarily small powers from divisor bounds and dyadic sums. -/
structure LateLoss (Ω ι : Type*) (t W R R₂ : ℝ) where
  squares : Finset Ω
  common : Finset Ω
  groups : Finset ι
  M : ι → ℝ
  failures : (i : ι) → ExceptionalGroup Ω (t ^ 62 * M i ^ 2) R W (M i)
  range : ∀ i ∈ groups, 0 < M i ∧ M i ≤ t ^ 270
  weights : (∑ i ∈ groups, (failures i).A ^ 3) ≤ t * (t ^ 1000 / W ^ 2)
  radicalSquares : (squares.card : ℝ) ≤
    t * (1 + (t ^ 1000) ^ 2 / (W * R * t ^ 5))
  radicalCommon : (common.card : ℝ) ≤
    t * (t ^ 1000 / R₂ + (t ^ 1000) ^ 2 / (t ^ 540 * R))

namespace LateLoss

variable {Ω ι : Type*} {t W R R₂ : ℝ} (s : LateLoss Ω ι t W R R₂)

def exceptional : Finset Ω := s.groups.biUnion fun i => (s.failures i).tests
def rejected : Finset Ω := s.squares ∪ s.common ∪ s.exceptional

theorem exceptional_le (p : Scales t W R R₂) :
    (s.exceptional.card : ℝ) ≤ 2 * target t W R / t ^ 4 := by
  have ht := one_pos.trans_le p.start
  have hr := (pow_pos ht 500).trans_le p.r
  have hw := p.w
  let K := 2 * target t W R / (t ^ 5 * (t ^ 1000 / W ^ 2))
  have hk : 0 ≤ K := by unfold K target; positivity
  calc
    _ ≤ ∑ i ∈ s.groups, (s.failures i).A ^ 3 * K := by
      refine union_cost s.groups _ _ ?_
      intro i hi
      obtain ⟨hm, hm'⟩ := s.range i hi
      have ha := (s.failures i).nonneg
      refine ((s.failures i).combined hr hw hm).trans ?_
      exact mul_le_mul_of_nonneg_left (group_saving p.start hw hm hm' p.r p.rle) (by positivity)
    _ ≤ t * (t ^ 1000 / W ^ 2) * K := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right s.weights hk
    _ = _ := by unfold K; field_simp

private theorem absorb_loss {a b : ℝ} (ht : 0 < t)
    (h : a ≤ t * b) (hs : t ^ 5 * b ≤ 2 * target t W R) :
    a ≤ 2 * target t W R / t ^ 4 := by
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ t * b * t ^ 4 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = t ^ 5 * b := by ring
    _ ≤ _ := hs

theorem total (p : Scales t W R R₂) :
    (s.rejected.card : ℝ) ≤ 6 * target t W R / t ^ 4 := by
  have ht := one_pos.trans_le p.start
  have hr := (pow_pos ht 500).trans_le p.r
  have hr₂ := (pow_pos ht 300).trans_le p.r₂
  have hsq := absorb_loss ht s.radicalSquares
    (large_square_saving p.start p.w p.wle hr p.rle)
  have hco := absorb_loss ht s.radicalCommon
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.start (by decide : 5 ≤ 40))
      (by positivity : 0 ≤ t ^ 1000 / R₂ + (t ^ 1000) ^ 2 / (t ^ 540 * R))).trans
      (common_saving p.start p.w p.wle hr p.rle p.r₂))
  have h₁ : (s.rejected.card : ℝ) ≤ ((s.squares ∪ s.common).card : ℝ) + s.exceptional.card := by
    exact_mod_cast card_union_le (s.squares ∪ s.common) s.exceptional
  have h₂ : ((s.squares ∪ s.common).card : ℝ) ≤ (s.squares.card : ℝ) + s.common.card := by
    exact_mod_cast card_union_le s.squares s.common
  have he := s.exceptional_le p
  calc
    _ ≤ ((s.squares.card : ℝ) + s.common.card) + s.exceptional.card :=
      h₁.trans (add_le_add h₂ le_rfl)
    _ ≤ _ := (add_le_add (add_le_add hsq hco) he).trans_eq (by ring)

end LateLoss
end BeyondBox.TwistAsymptotic
