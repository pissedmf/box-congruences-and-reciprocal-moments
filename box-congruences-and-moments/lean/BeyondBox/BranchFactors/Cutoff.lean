module

public import BeyondBox.BranchFactors.Cover
public import BeyondBox.BranchFactors.High
public import BeyondBox.BranchFactors.Low

/-!
# Height and repeated-factor cutoffs from the two fixed-pair comparisons
-/

@[expose] public section

noncomputable section

open Finset Real Filter BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.BranchFactors

variable {τ ι : Type*} [Fintype ι] {A : Reduced τ} {pairs : Datum → Prop}
    {m B : ℕ} {S : ℝ → Finset τ}

/-- The two geometric realizations needed for the radical estimate. -/
structure Models (pairs : Datum → Prop) (A : Reduced τ) where
  line : Line pairs A
  tuples : ∀ s : ℕ, 3 ≤ s → Blowups pairs A s

theorem radical_tail (hv : Truncated pairs) (M : Models pairs A) :
    Pointwise A.h A.W ∧ Dyadic A.h A.W :=
  ⟨M.line.pointwise hv,dyadic hv M.tuples⟩

namespace Cover

variable (G : Cover A ι m B)

/-- The height saving can be chosen after fixing any positive cutoff exponent. -/
theorem height_tail (hv : Truncated pairs) (M : Models pairs A)
    {δ σ : ℝ} (hd : 0 < δ) (hs : σ < 2) (hσ : σ < δ*((B:ℝ)/m-2))
    (hall : ∀ᶠ T : ℝ in atTop, ∀ t ∈ S T, T ^ (1+δ) ≤ A.h t ∧ (G.disc t:ℝ) ≤ T ^ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ((S T).card : ℝ) ≤ C * T^(2-σ) := by
  obtain ⟨hp,hy⟩ := radical_tail hv M
  apply high_tail hp hy G.hyperbolic G.cost_pos hd hs hσ
  filter_upwards [hall,eventually_gt_atTop (0:ℝ)] with T h ht t hx
  exact ⟨(h t hx).1,G.lower ht (h t hx).2⟩

include G in
/-- The published choice σ=(1-θ)/2000 and δ=1/500 gives strict slack. -/
theorem slack :
    (1-2*(m:ℝ)/B)/2000 < 2 ∧ (1-2*(m:ℝ)/B)/2000 < (1/500)*((B:ℝ)/m-2) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr G.positive
  have hz := G.hyperbolic
  have hb : 0 < (B:ℝ) := by linarith [(lt_div_iff₀ hm).mp hz]
  have he : 2*(m:ℝ)/B = 2 / ((B:ℝ)/m) := by field_simp
  rw [he]
  set z := (B:ℝ)/m
  have hz' : 0 < z := by linarith
  constructor
  · linarith [div_pos (by norm_num : (0:ℝ) < 2) hz']
  · field_simp
    nlinarith [sq_nonneg (z-2)]

theorem height_discard (hv : Truncated pairs) (M : Models pairs A)
    (hall : ∀ᶠ T : ℝ in atTop, ∀ t ∈ S T,
      T ^ ((1:ℝ)+1/500) < A.h t ∧ (G.disc t:ℝ) ≤ T ^ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ((S T).card : ℝ) ≤ C * T^(2-(1-2*(m:ℝ)/B)/2000) := by
  apply G.height_tail hv M (by norm_num : (0:ℝ)<1/500) G.slack.1 G.slack.2
  filter_upwards [hall] with T h t ht
  exact ⟨(h _ ht).1.le,(h _ ht).2⟩

end Cover

theorem k_discard (hv : Truncated pairs) (M : Models pairs A)
    (hall : ∀ᶠ T : ℝ in atTop, ∀ t ∈ S T,
      A.h t ≤ T ^ ((1:ℝ)+1/500) ∧ T ^ ((1:ℝ)/100) < A.K t) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ((S T).card : ℝ) ≤ C * T^(2+2*(1/500:ℝ)-1/100+ε) := by
  rw [show (2:ℝ)+2*(1/500) = 2*(1+1/500) by ring]
  exact repeated_tail (dyadic hv M.tuples) (by norm_num) (by norm_num) (by norm_num) hall

end BeyondBox.BranchFactors
